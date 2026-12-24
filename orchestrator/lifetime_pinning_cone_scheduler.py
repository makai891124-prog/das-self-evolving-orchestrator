"""Phase 18 / Cycle 9: Fine-Grained `θ` Pareto Sweep & Lifetime-Aware Chunk Pinning Scheduler.

Tests the Cycle 8 hypothesis on `10` deterministic shuffled seeds (`phase18_s01..s10`) plus
4 canonical DAGs (`100n/200n/500n/1000n` at `cap=12000`):
  1. Fine rational `θ ∈ {0/1, 1/10, 3/20, 1/5, 1/4, 3/10, 1/1}` (exact integer cross-multiplication
     `flush_num == 0 or cur_bytes * flush_den > flush_num * max_chunk_bytes`, zero float64 gating).
  2. **Lifetime-aware chunk pinning** (`pin_max_gap ∈ {0, 2, 5, 10}`): uses the static DAG
     reverse-Kahn remaining height `height_memo[u]` (already computed in `adaptive_flush`)
     as a proxy for remaining lifetime span. On an unrelated cone switch, flushes the chunk if
     `flush_num == 0 or cur_bytes * flush_den > flush_num * max_chunk_bytes` OR
     `max(cur_max_h, h_pick) - min(cur_min_h, h_pick) > pin_max_gap`.
     Evaluated pinning variants: `pin_1_4_gap{0,2,5,10}` (`θ = 1/4` plus gap guard) and
     `pin_1_1_gap{0,2,5,10}` (`θ = 1/1`, i.e. the byte threshold literally never fires (since
     `cur_bytes <= max_chunk_bytes`), so the gap guard dominates), separating pinning from
     byte-threshold effects. Note two measurement caveats: (a) `pin_max_gap` also triggers on
     intra-chunk chain-depth differences (`pin_1_4_gap0 == pin_1_1_gap0`), and (b) `theta_flushes`
     and `gap_flushes` are non-exclusive (both increment when both triggers fire simultaneously).
  3. `θ = 0/1` flushes on EVERY unrelated cone switch (including zero-byte chunks), exactly
     matching `lazy_root_cone_skyline_pack` (Phase 17 Wave-8 zero-byte guard preserved).
`points_weight == 0.0` strictly preserved.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, Dict, List, Mapping, Set

from orchestrator.adaptive_flush_cone_scheduler import _req_exact_int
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


def lifetime_pinning_cone_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
    flush_num: int = 1,
    flush_den: int = 4,
    pin_max_gap: int | None = None,
    cone_first: bool = True,
    tie_seed: str | None = None,
) -> Dict[str, Any]:
    """Pack DAG lazily with exact rational flush threshold AND optional lifetime-gap pinning guard."""
    max_chunk_bytes = _req_exact_int(max_chunk_bytes, "max_chunk_bytes", 1, 10**9)
    nodes, dep_map, rdeps_set, node_size = _validate_inputs(deps, sizes, max_chunk_bytes)
    flush_den = _req_exact_int(flush_den, "flush_den", 1, 1000)
    flush_num = _req_exact_int(flush_num, "flush_num", 0, flush_den)
    if pin_max_gap is not None:
        pin_max_gap = _req_exact_int(pin_max_gap, "pin_max_gap", 0, 100000)
    if type(cone_first) is not bool:
        raise ValueError(f"cone_first must be exact bool, got {type(cone_first).__name__}")
    if tie_seed is not None:
        if type(tie_seed) is not str:
            raise ValueError("tie_seed must be str or None")
        if len(tie_seed) > 256:
            raise ValueError("tie_seed length must be <= 256")

    gap_tag = "nogap" if pin_max_gap is None else f"gap{pin_max_gap}"
    method_name = f"pin_{flush_num}_{flush_den}_{gap_tag}_{'cf' if cone_first else 'ff'}"
    if not nodes:
        return {
            "method": method_name,
            "flush_num": flush_num,
            "flush_den": flush_den,
            "pin_max_gap": pin_max_gap,
            "cone_first": cone_first,
            "chunks": [],
            "cross_chunk_node_edges": 0,
            "minimal_hasse_chunk_edges": 0,
            "gap_flushes": 0,
            "theta_flushes": 0,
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
    cur_min_h: int | None = None
    cur_max_h: int | None = None
    active_cone: str | None = None
    active_cone_i = -1
    active_bit = 0
    theta_flushes = 0
    gap_flushes = 0

    def _finish_chunk() -> None:
        nonlocal cur_chunk, cur_bytes, cur_chunk_set, cur_chunk_cones, cur_min_h, cur_max_h
        if cur_chunk:
            chunks.append(cur_chunk)
            cur_chunk = []
            cur_bytes = 0
            cur_chunk_set = set()
            cur_chunk_cones = set()
            cur_min_h = None
            cur_max_h = None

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
            # cone_first=False defers chunk flush until after choosing `pick` (preferring fitting nodes first).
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

        h_pick = height_memo[pick]
        if (
            cur_chunk
            and dep_map[pick]
            and sum(1 for d in dep_map[pick] if d in cur_chunk_set) == 0
            and cone_of[pick] not in cur_chunk_cones
        ):
            trig_theta = flush_num == 0 or cur_bytes * flush_den > flush_num * max_chunk_bytes
            trig_gap = (
                pin_max_gap is not None
                and cur_min_h is not None
                and cur_max_h is not None
                and (max(cur_max_h, h_pick) - min(cur_min_h, h_pick)) > pin_max_gap
            )
            if trig_theta or trig_gap:
                if trig_theta:
                    theta_flushes += 1
                if trig_gap:
                    gap_flushes += 1
                _finish_chunk()

        if not cur_chunk and node_size[pick] > max_chunk_bytes:
            chunks.append([pick])
        else:
            cur_chunk.append(pick)
            cur_bytes += node_size[pick]
            cur_chunk_set.add(pick)
            cur_chunk_cones.add(cone_of[pick])
            cur_min_h = h_pick if cur_min_h is None else min(cur_min_h, h_pick)
            cur_max_h = h_pick if cur_max_h is None else max(cur_max_h, h_pick)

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
        "pin_max_gap": pin_max_gap,
        "cone_first": cone_first,
        "chunks": chunks,
        "cross_chunk_node_edges": cross_edges,
        "minimal_hasse_chunk_edges": hasse_edges,
        "theta_flushes": theta_flushes,
        "gap_flushes": gap_flushes,
    }


def _eval_variant(deps: Mapping[str, List[str]], sizes: Mapping[str, int], plan: Dict[str, Any]) -> Dict[str, Any]:
    sim = simulate_streaming_wavefront_liveness(deps, sizes, plan)
    return {
        "peak_resident_bytes": sim["peak_resident_bytes"],
        "chunks": len(plan["chunks"]),
        "cross_chunk_node_edges": plan["cross_chunk_node_edges"],
        "minimal_hasse_chunk_edges": plan["minimal_hasse_chunk_edges"],
        "theta_flushes": plan.get("theta_flushes", 0),
        "gap_flushes": plan.get("gap_flushes", 0),
    }


def run_phase18_lifetime_pinning_sweep(max_chunk_bytes: int = 12000) -> Dict[str, Any]:
    """Run controlled 10-seed fine θ + lifetime-aware chunk pinning sweep (44 configs)."""
    max_chunk_bytes = _req_exact_int(max_chunk_bytes, "max_chunk_bytes", 1, 10**9)
    families = [
        ("100node_5cone", build_100node_multicone_dag),
        ("200node_8cone", build_200node_8cone_dag),
        ("500node_12cone", build_500node_12cone_dag),
        ("1000node_16cone", build_1000node_16cone_dag),
    ]
    seeds = [f"phase18_s{i:02d}" for i in range(1, 11)]
    variant_specs = [
        ("theta_0_1", 0, 1, None),
        ("theta_1_10", 1, 10, None),
        ("theta_3_20", 3, 20, None),
        ("theta_1_5", 1, 5, None),
        ("theta_1_4", 1, 4, None),
        ("theta_3_10", 3, 10, None),
        ("theta_1_1", 1, 1, None),
        ("pin_1_4_gap0", 1, 4, 0),
        ("pin_1_4_gap2", 1, 4, 2),
        ("pin_1_4_gap5", 1, 4, 5),
        ("pin_1_4_gap10", 1, 4, 10),
        ("pin_1_1_gap0", 1, 1, 0),
        ("pin_1_1_gap2", 1, 1, 2),
        ("pin_1_1_gap5", 1, 1, 5),
        ("pin_1_1_gap10", 1, 1, 10),
    ]

    configs: List[Dict[str, Any]] = []
    theta_0_eq_lazy_all = True
    for fam_name, builder in families:
        base_deps, base_sizes = builder()
        # 1 canonical + 10 shuffled seeds = 11 per family -> 44 configs total
        cases = [("canonical", None, base_deps, base_sizes)]
        for s in seeds:
            sd, ss = relabel_dag_shuffled_names(base_deps, base_sizes, s)
            cases.append(("shuffled_10seed", s, sd, ss))

        for mode, seed, deps, sizes in cases:
            lazy_plan = lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes)
            packed_plan = packed_root_cone_skyline_pack(deps, sizes, max_chunk_bytes)
            noflush_plan = lazy_noflush_cone_skyline_pack(deps, sizes, max_chunk_bytes)
            metrics: Dict[str, Any] = {
                "lazy": _eval_variant(deps, sizes, lazy_plan),
                "packed": _eval_variant(deps, sizes, packed_plan),
                "lazy_noflush": _eval_variant(deps, sizes, noflush_plan),
            }
            for vname, fn, fd, gap in variant_specs:
                plan = lifetime_pinning_cone_skyline_pack(
                    deps, sizes, max_chunk_bytes, flush_num=fn, flush_den=fd, pin_max_gap=gap, cone_first=True
                )
                if vname == "theta_0_1" and plan["chunks"] != lazy_plan["chunks"]:
                    theta_0_eq_lazy_all = False
                metrics[vname] = _eval_variant(deps, sizes, plan)
            configs.append({"family": fam_name, "mode": mode, "seed": seed, "metrics": metrics})

    if not theta_0_eq_lazy_all:
        raise ValueError("theta_0_1 must equal lazy_root_cone_skyline_pack on all 44 configs")

    all_methods = ["lazy", "packed", "lazy_noflush"] + [v[0] for v in variant_specs]
    shuffled_family_stats: Dict[str, Dict[str, Any]] = {}
    exact_sums: Dict[Any, Any] = {}
    for fam_name, _ in families:
        sub = [c for c in configs if c["family"] == fam_name and c["mode"] == "shuffled_10seed"]
        fam_stats: Dict[str, Any] = {}
        for m in all_methods:
            peaks = [c["metrics"][m]["peak_resident_bytes"] for c in sub]
            chunks = [c["metrics"][m]["chunks"] for c in sub]
            cross = [c["metrics"][m]["cross_chunk_node_edges"] for c in sub]
            exact_sums[(fam_name, m)] = (sum(peaks), sum(chunks), len(sub))
            fam_stats[m] = {
                "mean_peak": round(sum(peaks) / len(peaks), 1),
                "min_peak": min(peaks),
                "max_peak": max(peaks),
                "mean_chunks": round(sum(chunks) / len(chunks), 2),
                "mean_cross": round(sum(cross) / len(cross), 2),
            }
        shuffled_family_stats[fam_name] = fam_stats

    shuffled_40 = [c for c in configs if c["mode"] == "shuffled_10seed"]
    vs_lazy_40: Dict[str, Dict[str, int]] = {}
    for vname, _, _, _ in variant_specs:
        wins = ties = losses = chunks_le = chunks_lt = both_win = 0
        for c in shuffled_40:
            mp = c["metrics"][vname]["peak_resident_bytes"]
            lp = c["metrics"]["lazy"]["peak_resident_bytes"]
            mc = c["metrics"][vname]["chunks"]
            lc = c["metrics"]["lazy"]["chunks"]
            if mp < lp:
                wins += 1
            elif mp == lp:
                ties += 1
            else:
                losses += 1
            if mc <= lc:
                chunks_le += 1
            if mc < lc:
                chunks_lt += 1
            if mp < lp and mc < lc:
                both_win += 1
        vs_lazy_40[vname] = {
            "peak_wins_of_40": wins,
            "peak_ties_of_40": ties,
            "peak_losses_of_40": losses,
            "chunks_le_lazy_of_40": chunks_le,
            "chunks_lt_lazy_of_40": chunks_lt,
            "strictly_beats_lazy_peak_and_chunks_of_40": both_win,
        }

    # Compute Pareto frontier on each shuffled family (minimizing mean_peak and mean_chunks).
    # Dominance uses EXACT integer sums (equal sample counts per family), never rounded means.
    pareto: Dict[str, List[str]] = {}
    for fam_name, _ in families:
        ex = {m: exact_sums[(fam_name, m)] for m in all_methods}
        front: List[str] = []
        for m in all_methods:
            pm, cm, _n = ex[m]
            dominated = any(
                (ex[o][0] <= pm and ex[o][1] <= cm)
                and (ex[o][0] < pm or ex[o][1] < cm)
                for o in all_methods
                if o != m
            )
            if not dominated:
                front.append(m)
        pareto[fam_name] = sorted(front, key=lambda m: (ex[m][0], ex[m][1], m))

    result: Dict[str, Any] = {
        "schema": "das.phase18_lifetime_pinning_sweep.v1",
        "cycle": 9,
        "phase": 18,
        "points_weight": 0.0,
        "max_chunk_bytes": max_chunk_bytes,
        "seeds": seeds,
        "config_count": len(configs),
        "shuffled_config_count": len(shuffled_40),
        "theta_0_1_equals_lazy_all_44": theta_0_eq_lazy_all,
        "variant_specs": [
            {"name": n, "flush_num": fn, "flush_den": fd, "pin_max_gap": gap}
            for n, fn, fd, gap in variant_specs
        ],
        "shuffled_family_stats": shuffled_family_stats,
        "vs_lazy_shuffled_40": vs_lazy_40,
        "pareto_frontier_shuffled": pareto,
        "configs": configs,
    }
    payload = json.dumps(result, sort_keys=True).encode("utf-8")
    result["receipt_sha256"] = hashlib.sha256(payload).hexdigest()
    return result


if __name__ == "__main__":
    out = run_phase18_lifetime_pinning_sweep(12000)
    print(json.dumps({k: v for k, v in out.items() if k != "configs"}, indent=2, sort_keys=True))
