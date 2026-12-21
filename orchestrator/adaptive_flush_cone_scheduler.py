"""Phase 17 / Cycle 8: Adaptive-Flush Cone-Locality Scheduler & Multi-Seed Pareto Sweep.

Directly tests Phase 16's breakthrough finding (chunk false-sharing lifetime coupling):
- `lazy_root_cone` (`θ = 0/4`, `cf`) flushes on EVERY unrelated cone switch (for non-empty chunks,
  winning `19/24` peak RAM vs post-Wave-7 `lazy_noflush`), at the cost of more chunks
  (`155.20` vs `137.00` on `1000n`).
- `lazy_noflush` never prematurely flushes, cutting chunks `24/24` vs `lazy` while inflating
  `1000n` mean peak by `+34,449.2` B in Phase 16 (note: `lazy_noflush` also differs from
  `theta_4_4_cf`/`theta_4_4_ff` in cone re-evaluation and ranking keys — multi-factor diff).

`adaptive_flush_cone_skyline_pack` interpolates smoothly via EXACT integer threshold
`flush_num == 0 or cur_bytes * flush_den > flush_num * max_chunk_bytes` (`flush_num / flush_den`
in `[0, 1]`, `1 <= flush_den <= 1000`), and evaluates two chunk-flush scoring modes:
  1. `cone_first=True` (`cf`, upstream `lazy` priority: pre-filters `fitting` and flushes an
     unfit non-empty chunk *before* scoring `cur_chunk_set`);
  2. `cone_first=False` (`ff`, control: scores `fits` ahead of `in_same_cone` and defers
     `_finish_chunk()` until *after* picking, so forced-flush picks still see the outgoing
     `cur_chunk_set` — both modes still prefer fitting nodes over `in_same_cone`).

Also adds a **fixed-cone tie-break permutation control** (keeping `cNN_*` cone prefixes
intact while randomizing node tie-break hashes; note `_pick_next_target_cone()` still breaks
cone ties by canonical `cone_list[i]`, and `_tie_key(u)` also randomizes ties among pulled
foreign-cone ready nodes) alongside `relabel_dag_shuffled_names` so ordering effects are
separated from `n_<10hex>` cone-partition shifts. `points_weight == 0.0` strictly preserved.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, Dict, List, Mapping, Set

from orchestrator.cone_aware_streaming_scheduler import (
    _compute_cone_ids,
    build_200node_8cone_dag,
)
from orchestrator.lazy_noflush_cone_scheduler import lazy_noflush_cone_skyline_pack
from orchestrator.lazy_root_cone_scheduler import (
    _compute_hasse_edges,
    _validate_inputs,
    build_500node_12cone_dag,
    lazy_root_cone_skyline_pack,
)
from orchestrator.packed_root_cone_scheduler import (
    build_1000node_16cone_dag,
    packed_root_cone_skyline_pack,
    relabel_dag_shuffled_names,
)
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)


def _req_exact_int(val: Any, name: str, lo: int | None = None, hi: int | None = None) -> int:
    if type(val) is not int:
        raise ValueError(f"{name} must be exact int, got {type(val).__name__}")
    if lo is not None and val < lo:
        raise ValueError(f"{name} must be >= {lo}, got {val}")
    if hi is not None and val > hi:
        raise ValueError(f"{name} must be <= {hi}, got {val}")
    return val


def adaptive_flush_cone_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
    flush_num: int = 0,
    flush_den: int = 4,
    cone_first: bool = True,
    tie_seed: str | None = None,
) -> Dict[str, Any]:
    """Pack DAG lazily with exact rational unrelated-cone flush threshold `flush_num / flush_den`."""
    nodes, dep_map, rdeps_set, node_size = _validate_inputs(deps, sizes, max_chunk_bytes)
    flush_den = _req_exact_int(flush_den, "flush_den", 1, 1000)
    flush_num = _req_exact_int(flush_num, "flush_num", 0, flush_den)
    if type(cone_first) is not bool:
        raise ValueError(f"cone_first must be exact bool, got {type(cone_first).__name__}")
    if tie_seed is not None and type(tie_seed) is not str:
        raise ValueError("tie_seed must be str or None")

    method_name = f"adaptive_flush_{flush_num}_{flush_den}_{'cf' if cone_first else 'ff'}"
    if not nodes:
        return {
            "method": method_name,
            "flush_num": flush_num,
            "flush_den": flush_den,
            "cone_first": cone_first,
            "chunks": [],
            "cross_chunk_node_edges": 0,
            "minimal_hasse_chunk_edges": 0,
        }

    def _tie_key(u: str) -> str:
        if tie_seed is None:
            return u
        return hashlib.sha256(f"{tie_seed}:{u}".encode("utf-8")).hexdigest()[:16]

    rdeps: Dict[str, List[str]] = {u: sorted(rdeps_set[u]) for u in nodes}
    cone_of = _compute_cone_ids(nodes, dep_map)
    cone_list = sorted(set(cone_of.values()))
    cone_idx: Dict[str, int] = {c: i for i, c in enumerate(cone_list)}
    n_cones = len(cone_list)
    node_cone_i: Dict[str, int] = {u: cone_idx[cone_of[u]] for u in nodes}

    # Iterative reverse-Kahn pass: longest remaining height + descendant-cone bitmask.
    height_memo: Dict[str, int] = {}
    cone_desc_mask: Dict[str, int] = {}
    outdeg = {u: len(rdeps[u]) for u in nodes}
    stack = [u for u in nodes if outdeg[u] == 0]
    while stack:
        u = stack.pop()
        mask = 1 << node_cone_i[u]
        if not rdeps[u]:
            height_memo[u] = 0
        else:
            best_h = 0
            for nxt in rdeps[u]:
                if height_memo[nxt] > best_h:
                    best_h = height_memo[nxt]
                mask |= cone_desc_mask[nxt]
            height_memo[u] = 1 + best_h
        cone_desc_mask[u] = mask
        for p in dep_map[u]:
            outdeg[p] -= 1
            if outdeg[p] == 0:
                stack.append(p)

    indeg = {u: len(dep_map[u]) for u in nodes}
    ready: Set[str] = {u for u in nodes if indeg[u] == 0}
    last_consumer_remaining: Dict[str, int] = {u: len(rdeps[u]) for u in nodes}

    remaining_in_cone = [0] * n_cones
    remaining_nonroot_in_cone = [0] * n_cones
    own_remaining_bytes = [0] * n_cones
    started_cone = [False] * n_cones
    closure_count = [0] * n_cones
    closure_cost = [0] * n_cones
    closure_ready_count = [0] * n_cones
    for u in nodes:
        ci = node_cone_i[u]
        sz = node_size[u]
        remaining_in_cone[ci] += 1
        own_remaining_bytes[ci] += sz
        if dep_map[u]:
            remaining_nonroot_in_cone[ci] += 1
        is_rdy = u in ready
        m = cone_desc_mask[u]
        while m:
            lsb = m & -m
            k = lsb.bit_length() - 1
            m ^= lsb
            closure_count[k] += 1
            closure_cost[k] += sz
            if is_rdy:
                closure_ready_count[k] += 1

    chunks: List[List[str]] = []
    cur_chunk: List[str] = []
    cur_bytes = 0
    cur_chunk_set: Set[str] = set()
    cur_chunk_cones: Set[str] = set()
    active_cone: str | None = None
    active_cone_i = -1
    active_bit = 0

    def _finish_chunk() -> None:
        nonlocal cur_chunk, cur_bytes, cur_chunk_set, cur_chunk_cones
        if cur_chunk:
            chunks.append(cur_chunk)
            cur_chunk = []
            cur_bytes = 0
            cur_chunk_set = set()
            cur_chunk_cones = set()

    def _eviction_gain(u: str) -> int:
        return sum(1 for d in dep_map[u] if last_consumer_remaining[d] == 1)

    def _pick_next_target_cone() -> int:
        candidates = [i for i in range(n_cones) if remaining_in_cone[i] > 0]
        non_root_cands = [i for i in candidates if remaining_nonroot_in_cone[i] > 0]
        pool = non_root_cands if non_root_cands else candidates
        return min(
            pool,
            key=lambda i: (
                0 if closure_ready_count[i] > 0 else 1,
                0 if started_cone[i] else 1,
                closure_cost[i] - own_remaining_bytes[i],
                closure_count[i],
                cone_list[i],
            ),
        )

    while ready:
        if active_cone_i < 0 or remaining_in_cone[active_cone_i] == 0:
            active_cone_i = _pick_next_target_cone()
            active_cone = cone_list[active_cone_i]
            active_bit = 1 << active_cone_i

        demand_ready = [u for u in ready if cone_desc_mask[u] & active_bit]
        if not demand_ready:
            active_cone_i = _pick_next_target_cone()
            active_cone = cone_list[active_cone_i]
            active_bit = 1 << active_cone_i
            demand_ready = [u for u in ready if cone_desc_mask[u] & active_bit] or list(ready)

        if cone_first:
            fitting = [u for u in demand_ready if cur_bytes + node_size[u] <= max_chunk_bytes]
            if cur_chunk and not fitting:
                _finish_chunk()
                fitting = demand_ready
            elif not cur_chunk and not fitting:
                fitting = demand_ready
            pick = max(
                fitting,
                key=lambda u: (
                    1 if cone_of[u] == active_cone else 0,
                    sum(1 for d in dep_map[u] if d in cur_chunk_set),
                    _eviction_gain(u),
                    -sum(1 for nxt in rdeps[u] if not (cone_desc_mask[nxt] & active_bit)),
                    height_memo[u],
                    _tie_key(u),
                ),
            )
        else:
            # Deferred-flush scoring control: prefers `fits` ahead of `in_same_cone` and defers
            # `_finish_chunk()` until after selection (forced-flush picks see outgoing `cur_chunk_set`).
            pick = max(
                demand_ready,
                key=lambda u: (
                    1 if (not cur_chunk or cur_bytes + node_size[u] <= max_chunk_bytes) else 0,
                    1 if cone_of[u] == active_cone else 0,
                    sum(1 for d in dep_map[u] if d in cur_chunk_set),
                    _eviction_gain(u),
                    -sum(1 for nxt in rdeps[u] if not (cone_desc_mask[nxt] & active_bit)),
                    height_memo[u],
                    _tie_key(u),
                ),
            )
            if cur_chunk and cur_bytes + node_size[pick] > max_chunk_bytes:
                _finish_chunk()

        # Exact rational thresholded flush on unrelated cone switch:
        # `0/den` flushes every non-empty chunk (exact `lazy`, incl. 0-byte chunks); `den/den` never premature-flushes.
        if (
            cur_chunk
            and dep_map[pick]
            and sum(1 for d in dep_map[pick] if d in cur_chunk_set) == 0
            and cone_of[pick] not in cur_chunk_cones
            and (flush_num == 0 or cur_bytes * flush_den > flush_num * max_chunk_bytes)
        ):
            _finish_chunk()

        if not cur_chunk and node_size[pick] > max_chunk_bytes:
            chunks.append([pick])
        else:
            cur_chunk.append(pick)
            cur_bytes += node_size[pick]
            cur_chunk_set.add(pick)
            cur_chunk_cones.add(cone_of[pick])

        ready.remove(pick)
        ci_pick = node_cone_i[pick]
        sz_pick = node_size[pick]
        remaining_in_cone[ci_pick] -= 1
        own_remaining_bytes[ci_pick] -= sz_pick
        if dep_map[pick]:
            remaining_nonroot_in_cone[ci_pick] -= 1
        started_cone[ci_pick] = True
        m_pick = cone_desc_mask[pick]
        while m_pick:
            lsb = m_pick & -m_pick
            k = lsb.bit_length() - 1
            m_pick ^= lsb
            closure_count[k] -= 1
            closure_cost[k] -= sz_pick
            closure_ready_count[k] -= 1
        for d in dep_map[pick]:
            last_consumer_remaining[d] -= 1
        for nxt in rdeps[pick]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.add(nxt)
                m_nxt = cone_desc_mask[nxt]
                while m_nxt:
                    lsb = m_nxt & -m_nxt
                    k = lsb.bit_length() - 1
                    m_nxt ^= lsb
                    closure_ready_count[k] += 1

    _finish_chunk()
    cross_edges, hasse_edges = _compute_hasse_edges(chunks, dep_map)
    return {
        "method": method_name,
        "flush_num": flush_num,
        "flush_den": flush_den,
        "cone_first": cone_first,
        "chunks": chunks,
        "cross_chunk_node_edges": cross_edges,
        "minimal_hasse_chunk_edges": hasse_edges,
    }


def _sim(deps: Dict[str, List[str]], sizes: Dict[str, int], packed: Dict[str, Any]) -> Dict[str, Any]:
    res = simulate_streaming_wavefront_liveness(deps, sizes, packed)
    return {
        "peak_live_bytes": int(res["peak_resident_bytes"]),
        "chunk_count": int(res["chunk_count"]),
        "cross_chunk_node_edges": int(res["cross_chunk_node_edges"]),
        "minimal_hasse_chunk_edges": int(res.get("minimal_hasse_chunk_edges", packed.get("minimal_hasse_chunk_edges", 0))),
    }


def run_phase17_adaptive_flush_sweep(max_chunk_bytes: int = 12000) -> Dict[str, Any]:
    """Run controlled adaptive-flush threshold sweep + fixed-cone tie-break control."""
    families = [
        ("100node_5cone", build_100node_multicone_dag),
        ("200node_8cone", build_200node_8cone_dag),
        ("500node_12cone", build_500node_12cone_dag),
        ("1000node_16cone", build_1000node_16cone_dag),
    ]
    seeds = ["phase17_s1", "phase17_s2", "phase17_s3", "phase17_s4", "phase17_s5"]
    sweep_specs = [
        ("theta_0_4_cf", 0, 4, True),
        ("theta_1_4_cf", 1, 4, True),
        ("theta_2_4_cf", 2, 4, True),
        ("theta_3_4_cf", 3, 4, True),
        ("theta_4_4_cf", 4, 4, True),
        ("theta_0_4_ff", 0, 4, False),
        ("theta_2_4_ff", 2, 4, False),
        ("theta_4_4_ff", 4, 4, False),
    ]

    configs: List[Dict[str, Any]] = []
    eq_all_canonical = True
    for fam_name, builder in families:
        deps, sizes = builder()
        # 1. Canonical
        m_can: Dict[str, Any] = {
            "lazy": _sim(deps, sizes, lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
            "packed": _sim(deps, sizes, packed_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
            "lazy_noflush": _sim(deps, sizes, lazy_noflush_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
        }
        for label, num, den, cf in sweep_specs:
            m_can[label] = _sim(
                deps, sizes,
                adaptive_flush_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes, flush_num=num, flush_den=den, cone_first=cf),
            )
        # Sanity (-O safe): theta_0_4_cf == lazy identically on canonical!
        is_eq = m_can["theta_0_4_cf"] == m_can["lazy"]
        eq_all_canonical = eq_all_canonical and is_eq
        if not is_eq:
            raise AssertionError(f"theta_0_4_cf != lazy on canonical {fam_name}")
        configs.append({
            "config": f"{fam_name}_canonical_cap{max_chunk_bytes}",
            "dag_family": fam_name,
            "mode": "canonical",
            "seed": None,
            "node_count": len(deps),
            "methods": m_can,
        })

        # 2. End-to-end hash-scrambled names (5 seeds)
        for sd in seeds:
            s_deps, s_sizes = relabel_dag_shuffled_names(deps, sizes, seed=sd)
            m_sh: Dict[str, Any] = {
                "lazy": _sim(s_deps, s_sizes, lazy_root_cone_skyline_pack(s_deps, s_sizes, max_chunk_bytes=max_chunk_bytes)),
                "packed": _sim(s_deps, s_sizes, packed_root_cone_skyline_pack(s_deps, s_sizes, max_chunk_bytes=max_chunk_bytes)),
                "lazy_noflush": _sim(s_deps, s_sizes, lazy_noflush_cone_skyline_pack(s_deps, s_sizes, max_chunk_bytes=max_chunk_bytes)),
            }
            for label, num, den, cf in sweep_specs:
                m_sh[label] = _sim(
                    s_deps, s_sizes,
                    adaptive_flush_cone_skyline_pack(s_deps, s_sizes, max_chunk_bytes=max_chunk_bytes, flush_num=num, flush_den=den, cone_first=cf),
                )
            configs.append({
                "config": f"{fam_name}_{sd}_shuffled_cap{max_chunk_bytes}",
                "dag_family": fam_name,
                "mode": "shuffled_names",
                "seed": sd,
                "node_count": len(deps),
                "methods": m_sh,
            })

        # 3. Fixed-cone tie-break-only control (preserves cNN_* prefixes, 5 seeds)
        for sd in seeds:
            m_fc: Dict[str, Any] = {}
            for label, num, den, cf in sweep_specs:
                m_fc[label] = _sim(
                    deps, sizes,
                    adaptive_flush_cone_skyline_pack(
                        deps, sizes, max_chunk_bytes=max_chunk_bytes,
                        flush_num=num, flush_den=den, cone_first=cf, tie_seed=sd,
                    ),
                )
            configs.append({
                "config": f"{fam_name}_{sd}_fixed_cone_tie_cap{max_chunk_bytes}",
                "dag_family": fam_name,
                "mode": "fixed_cone_tie",
                "seed": sd,
                "node_count": len(deps),
                "methods": m_fc,
            })

    # Compute per-family means for both shuffled_names and fixed_cone_tie modes
    def _agg(mode_name: str, method_keys: List[str]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for fam_name, _ in families:
            sub = [c for c in configs if c["dag_family"] == fam_name and c["mode"] == mode_name]
            fobj: Dict[str, Any] = {}
            for mk in method_keys:
                peaks = [c["methods"][mk]["peak_live_bytes"] for c in sub]
                chunks = [c["methods"][mk]["chunk_count"] for c in sub]
                cross = [c["methods"][mk]["cross_chunk_node_edges"] for c in sub]
                fobj[mk] = {
                    "mean_peak": round(sum(peaks) / len(peaks), 1),
                    "min_peak": min(peaks),
                    "max_peak": max(peaks),
                    "mean_chunks": round(sum(chunks) / len(chunks), 2),
                    "mean_cross": round(sum(cross) / len(cross), 2),
                }
            out[fam_name] = fobj
        return out

    all_sh_keys = ["lazy", "packed", "lazy_noflush"] + [s[0] for s in sweep_specs]
    cf_keys = [s[0] for s in sweep_specs]
    shuffled_stats = _agg("shuffled_names", all_sh_keys)
    fixed_cone_stats = _agg("fixed_cone_tie", cf_keys)

    # Identify exact Pareto-undominated (mean_peak, mean_chunks) methods on 1000n shuffled
    def _pareto_2d(fstat: Dict[str, Any]) -> List[str]:
        keys = list(fstat.keys())
        undom = []
        for a in keys:
            pa, ca = fstat[a]["mean_peak"], fstat[a]["mean_chunks"]
            dominated = any(
                b != a
                and fstat[b]["mean_peak"] <= pa
                and fstat[b]["mean_chunks"] <= ca
                and (fstat[b]["mean_peak"] < pa or fstat[b]["mean_chunks"] < ca)
                for b in keys
            )
            if not dominated:
                undom.append(a)
        return sorted(undom, key=lambda k: (fstat[k]["mean_peak"], fstat[k]["mean_chunks"]))

    pareto_shuffled = {fam: _pareto_2d(shuffled_stats[fam]) for fam, _ in families}
    pareto_fixed_cone = {fam: _pareto_2d(fixed_cone_stats[fam]) for fam, _ in families}

    # Exact counts of theta_0_4_cf vs theta_4_4_cf and theta_1_4_cf vs lazy (shuffled_names, 20 configs)
    sh_cfgs = [c for c in configs if c["mode"] == "shuffled_names"]
    cf_vs_ff_peak = {}
    for th in ("0_4", "2_4", "4_4"):
        cf_k, ff_k = f"theta_{th}_cf", f"theta_{th}_ff"
        cf_vs_ff_peak[th] = {
            "cf_wins": sum(1 for c in sh_cfgs if c["methods"][cf_k]["peak_live_bytes"] < c["methods"][ff_k]["peak_live_bytes"]),
            "ties": sum(1 for c in sh_cfgs if c["methods"][cf_k]["peak_live_bytes"] == c["methods"][ff_k]["peak_live_bytes"]),
            "ff_wins": sum(1 for c in sh_cfgs if c["methods"][cf_k]["peak_live_bytes"] > c["methods"][ff_k]["peak_live_bytes"]),
        }

    # Check theta_1_4_cf / theta_2_4_cf vs lazy (theta_0_4_cf) across all 20 shuffled configs
    sweet_spot_vs_lazy: Dict[str, Any] = {}
    for label in ("theta_1_4_cf", "theta_2_4_cf", "theta_3_4_cf", "theta_4_4_cf"):
        sweet_spot_vs_lazy[label] = {
            "peak_wins_of_20": sum(1 for c in sh_cfgs if c["methods"][label]["peak_live_bytes"] < c["methods"]["lazy"]["peak_live_bytes"]),
            "peak_ties_of_20": sum(1 for c in sh_cfgs if c["methods"][label]["peak_live_bytes"] == c["methods"]["lazy"]["peak_live_bytes"]),
            "peak_losses_of_20": sum(1 for c in sh_cfgs if c["methods"][label]["peak_live_bytes"] > c["methods"]["lazy"]["peak_live_bytes"]),
            "chunks_le_lazy_of_20": sum(1 for c in sh_cfgs if c["methods"][label]["chunk_count"] <= c["methods"]["lazy"]["chunk_count"]),
        }

    payload: Dict[str, Any] = {
        "schema": "phase17_adaptive_flush_sweep.v1",
        "phase": 17,
        "cycle": 8,
        "points_weight": 0.0,
        "max_chunk_bytes": max_chunk_bytes,
        "seeds": seeds,
        "sweep_specs": [{"label": l, "flush_num": n, "flush_den": d, "cone_first": cf} for l, n, d, cf in sweep_specs],
        "config_count": len(configs),
        "theta_0_4_cf_equals_lazy_canonical": eq_all_canonical,
        "shuffled_family_stats": shuffled_stats,
        "fixed_cone_tie_family_stats": fixed_cone_stats,
        "pareto_frontier_shuffled": pareto_shuffled,
        "pareto_frontier_fixed_cone_tie": pareto_fixed_cone,
        "cone_first_vs_fits_first_shuffled_20": cf_vs_ff_peak,
        "threshold_vs_lazy_shuffled_20": sweet_spot_vs_lazy,
        "configs": configs,
    }
    payload["receipt_sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return payload
