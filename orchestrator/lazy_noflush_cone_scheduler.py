"""Phase 16 / Cycle 7: Lazy-NoFlush Cone-Closure Scheduler & Multi-Seed Shuffled 6-Way Benchmark.

Tests the exact Cycle 6 scientific hypothesis:
- NO upfront micro-root prefix compaction (eliminating `packed_root_cone`'s cross-cone pinning
  penalty of up to +86,694 B on `1000node_16cone_shuffled_cap12000`);
- NO premature cross-cone chunk flush (keeping `packed_root_cone`'s tight chunk count while
  continuing to stream ready nodes strictly inside `max_chunk_bytes`).

Evaluates 6 schedulers across 24 configs (4 canonical + 5 random seeds x 4 DAG sizes at cap=12000)
and reports ALL wins, ties, and losses honestly (`points_weight == 0.0`).
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, Dict, List, Mapping, Set, Tuple

from orchestrator.cone_aware_streaming_scheduler import (
    _compute_cone_ids,
    build_200node_8cone_dag,
    cone_aware_skyline_pack,
)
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
from orchestrator.wavefront_skyline_scheduler import (
    naive_lex_topo_pack,
    wavefront_skyline_pack,
)


def lazy_noflush_cone_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
) -> Dict[str, Any]:
    """Stream cones lazily with ZERO upfront root prefix chunk and ZERO premature cross-cone flush."""
    nodes, dep_map_sets, _rdeps_sets, node_size = _validate_inputs(deps, sizes, max_chunk_bytes)
    if not nodes:
        return {
            "method": "lazy_noflush_cone_skyline_pack",
            "chunks": [],
            "cross_chunk_node_edges": 0,
            "minimal_hasse_chunk_edges": 0,
        }

    dep_map: Dict[str, List[str]] = {u: sorted(dep_map_sets[u]) for u in nodes}
    rdeps: Dict[str, List[str]] = {u: [] for u in nodes}
    for u, ds in dep_map.items():
        for d in ds:
            rdeps[d].append(u)
    for u in rdeps:
        rdeps[u].sort()

    # Single reverse-Kahn pass computes longest remaining height and descendant-cone bitmask `cone_desc_mask`.
    cone_of = _compute_cone_ids(nodes, dep_map_sets)
    cone_list = sorted(set(cone_of.values()))
    cone_idx: Dict[str, int] = {c: i for i, c in enumerate(cone_list)}
    n_cones = len(cone_list)
    node_cone_i: Dict[str, int] = {u: cone_idx[cone_of[u]] for u in nodes}

    height_memo: Dict[str, int] = {}
    cone_desc_mask: Dict[str, int] = {}
    outdeg_rem = {u: len(rdeps[u]) for u in nodes}
    stk = [u for u in nodes if outdeg_rem[u] == 0]
    while stk:
        u = stk.pop()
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
            outdeg_rem[p] -= 1
            if outdeg_rem[p] == 0:
                stack_append = stk.append
                stack_append(p)

    indeg = {u: len(dep_map[u]) for u in nodes}
    ready: Set[str] = {u for u in nodes if indeg[u] == 0}
    scheduled: Set[str] = set()
    last_consumer_remaining: Dict[str, int] = {u: len(rdeps[u]) for u in nodes}

    # Incremental per-cone closure counters maintained via `cone_desc_mask` (zero repeated DFS, zero self-counting).
    remaining_in_cone = [0] * n_cones
    remaining_nonroot_in_cone = [0] * n_cones
    own_remaining_bytes = [0] * n_cones
    own_ready_count = [0] * n_cones
    closure_count = [0] * n_cones
    closure_cost = [0] * n_cones
    for u in nodes:
        ci = node_cone_i[u]
        sz = node_size[u]
        remaining_in_cone[ci] += 1
        own_remaining_bytes[ci] += sz
        if dep_map[u]:
            remaining_nonroot_in_cone[ci] += 1
        if u in ready:
            own_ready_count[ci] += 1
        m = cone_desc_mask[u]
        while m:
            lsb = m & -m
            k = lsb.bit_length() - 1
            m ^= lsb
            closure_count[k] += 1
            closure_cost[k] += sz

    chunks: List[List[str]] = []
    cur_chunk: List[str] = []
    cur_bytes = 0

    def _finish_chunk() -> None:
        nonlocal cur_chunk, cur_bytes
        if cur_chunk:
            chunks.append(cur_chunk)
            cur_chunk = []
            cur_bytes = 0

    def _emit(u: str) -> None:
        nonlocal cur_bytes
        sz = node_size[u]
        if cur_chunk and cur_bytes + sz > max_chunk_bytes:
            _finish_chunk()
        cur_chunk.append(u)
        cur_bytes += sz
        if sz > max_chunk_bytes:
            _finish_chunk()
        ready.discard(u)
        scheduled.add(u)
        ci_u = node_cone_i[u]
        remaining_in_cone[ci_u] -= 1
        own_remaining_bytes[ci_u] -= sz
        if dep_map[u]:
            remaining_nonroot_in_cone[ci_u] -= 1
        own_ready_count[ci_u] -= 1
        m_u = cone_desc_mask[u]
        while m_u:
            lsb = m_u & -m_u
            k = lsb.bit_length() - 1
            m_u ^= lsb
            closure_count[k] -= 1
            closure_cost[k] -= sz
        for d in dep_map[u]:
            last_consumer_remaining[d] -= 1
        for nxt in rdeps[u]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0 and nxt not in scheduled:
                ready.add(nxt)
                own_ready_count[node_cone_i[nxt]] += 1

    def _pick_next_cone() -> int | None:
        candidates = [i for i in range(n_cones) if remaining_in_cone[i] > 0]
        if not candidates:
            return None
        # Prefer cones with unfinished non-root consumer nodes so shared roots are pulled on demand.
        non_root = [i for i in candidates if remaining_nonroot_in_cone[i] > 0]
        pool = non_root if non_root else candidates
        return min(
            pool,
            key=lambda i: (
                0 if (closure_count[i] - remaining_in_cone[i]) == 0 else 1,
                closure_cost[i] - own_remaining_bytes[i],
                -own_ready_count[i],
                remaining_in_cone[i],
                cone_list[i],
            ),
        )

    total = len(nodes)
    while len(scheduled) < total:
        ci = _pick_next_cone()
        if ci is None:
            raise RuntimeError("No remaining cone while nodes remain unscheduled")
        active_cone = cone_list[ci]
        active_bit = 1 << ci
        cand = [u for u in ready if cone_desc_mask[u] & active_bit]
        if not cand:
            cand = list(ready)
        if not cand:
            raise RuntimeError("Cycle detected or deadlocked DAG")

        def _node_priority(u: str) -> Tuple[int, int, int, int, int, str]:
            sz = node_size[u]
            fits = 0 if (not cur_chunk or cur_bytes + sz <= max_chunk_bytes) else 1
            kills = sum(1 for d in dep_map[u] if last_consumer_remaining[d] == 1)
            in_same_cone = 0 if cone_of[u] == active_cone else 1
            # Structural priority with deterministic node-name tie-breaker `u`.
            return (fits, in_same_cone, -kills, -height_memo[u], sz, u)

        nxt = min(cand, key=_node_priority)
        _emit(nxt)

    _finish_chunk()
    cross_edges, hasse_edges = _compute_hasse_edges(chunks, dep_map_sets)

    return {
        "method": "lazy_noflush_cone_skyline_pack",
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


def _run_6way_config(
    name: str,
    dag_family: str,
    seed: str | None,
    deps: Dict[str, List[str]],
    sizes: Dict[str, int],
    max_chunk_bytes: int,
) -> Dict[str, Any]:
    methods = {
        "wavefront": _sim(deps, sizes, wavefront_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
        "naive": _sim(deps, sizes, naive_lex_topo_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
        "cone_aware": _sim(deps, sizes, cone_aware_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
        "lazy": _sim(deps, sizes, lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
        "packed": _sim(deps, sizes, packed_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
        "lazy_noflush": _sim(deps, sizes, lazy_noflush_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)),
    }
    return {
        "config": name,
        "dag_family": dag_family,
        "seed": seed,
        "node_count": len(deps),
        "max_chunk_bytes": max_chunk_bytes,
        "shuffled": seed is not None,
        "methods": methods,
    }


def run_phase16_multiseed_benchmark(max_chunk_bytes: int = 12000) -> Dict[str, Any]:
    """Run controlled 6-way x 24-config sweep (4 canonical + 5 seeds x 4 DAG sizes)."""
    if type(max_chunk_bytes) is not int or max_chunk_bytes <= 0:
        raise ValueError(f"max_chunk_bytes must be positive exact int, got {max_chunk_bytes!r}")
    families = [
        ("100node_5cone", build_100node_multicone_dag),
        ("200node_8cone", build_200node_8cone_dag),
        ("500node_12cone", build_500node_12cone_dag),
        ("1000node_16cone", build_1000node_16cone_dag),
    ]
    seeds = ["phase16_s1", "phase16_s2", "phase16_s3", "phase16_s4", "phase16_s5"]

    configs: List[Dict[str, Any]] = []
    for fam_name, builder in families:
        deps, sizes = builder()
        configs.append(_run_6way_config(f"{fam_name}_canonical_cap{max_chunk_bytes}", fam_name, None, deps, sizes, max_chunk_bytes))
        for sd in seeds:
            s_deps, s_sizes = relabel_dag_shuffled_names(deps, sizes, seed=sd)
            configs.append(_run_6way_config(f"{fam_name}_{sd}_cap{max_chunk_bytes}", fam_name, sd, s_deps, s_sizes, max_chunk_bytes))

    other_methods = ("wavefront", "naive", "cone_aware", "lazy", "packed")
    wins_vs_peak: Dict[str, int] = {}
    ties_vs_peak: Dict[str, int] = {}
    losses_vs_peak: Dict[str, int] = {}
    shuffled_wins_vs_peak: Dict[str, int] = {}
    shuffled_configs = [c for c in configs if c["shuffled"]]

    for m in other_methods:
        wins_vs_peak[m] = sum(1 for c in configs if c["methods"]["lazy_noflush"]["peak_live_bytes"] < c["methods"][m]["peak_live_bytes"])
        ties_vs_peak[m] = sum(1 for c in configs if c["methods"]["lazy_noflush"]["peak_live_bytes"] == c["methods"][m]["peak_live_bytes"])
        losses_vs_peak[m] = sum(1 for c in configs if c["methods"]["lazy_noflush"]["peak_live_bytes"] > c["methods"][m]["peak_live_bytes"])
        shuffled_wins_vs_peak[m] = sum(1 for c in shuffled_configs if c["methods"]["lazy_noflush"]["peak_live_bytes"] < c["methods"][m]["peak_live_bytes"])

    # Per-family shuffled statistics (mean / min / max peak RAM across 5 seeds)
    family_stats: Dict[str, Any] = {}
    for fam_name, _ in families:
        sub = [c for c in shuffled_configs if c["dag_family"] == fam_name]
        fstat: Dict[str, Any] = {}
        for m in (*other_methods, "lazy_noflush"):
            peaks = [c["methods"][m]["peak_live_bytes"] for c in sub]
            chunks = [c["methods"][m]["chunk_count"] for c in sub]
            cross = [c["methods"][m]["cross_chunk_node_edges"] for c in sub]
            fstat[m] = {
                "mean_peak": round(sum(peaks) / len(peaks), 1),
                "min_peak": min(peaks),
                "max_peak": max(peaks),
                "mean_chunks": round(sum(chunks) / len(chunks), 2),
                "mean_cross": round(sum(cross) / len(cross), 2),
            }
        family_stats[fam_name] = fstat

    lowest_peak_all6 = sum(
        1 for c in configs
        if c["methods"]["lazy_noflush"]["peak_live_bytes"] == min(v["peak_live_bytes"] for v in c["methods"].values())
    )
    lowest_peak_shuffled = sum(
        1 for c in shuffled_configs
        if c["methods"]["lazy_noflush"]["peak_live_bytes"] == min(v["peak_live_bytes"] for v in c["methods"].values())
    )
    chunks_le_lazy = sum(1 for c in configs if c["methods"]["lazy_noflush"]["chunk_count"] <= c["methods"]["lazy"]["chunk_count"])
    chunks_le_packed = sum(1 for c in configs if c["methods"]["lazy_noflush"]["chunk_count"] <= c["methods"]["packed"]["chunk_count"])

    payload: Dict[str, Any] = {
        "schema": "phase16_lazy_noflush_multiseed_benchmark.v1",
        "phase": 16,
        "points_weight": 0.0,
        "max_chunk_bytes": max_chunk_bytes,
        "seeds": seeds,
        "config_count": len(configs),
        "shuffled_config_count": len(shuffled_configs),
        "summary_counts": {
            "lowest_peak_all6_of_24": lowest_peak_all6,
            "lowest_peak_shuffled_of_20": lowest_peak_shuffled,
            "wins_vs_peak_of_24": wins_vs_peak,
            "ties_vs_peak_of_24": ties_vs_peak,
            "losses_vs_peak_of_24": losses_vs_peak,
            "shuffled_wins_vs_peak_of_20": shuffled_wins_vs_peak,
            "chunks_le_lazy_of_24": chunks_le_lazy,
            "chunks_le_packed_of_24": chunks_le_packed,
        },
        "shuffled_family_stats": family_stats,
        "configs": configs,
    }
    payload["receipt_sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return payload
