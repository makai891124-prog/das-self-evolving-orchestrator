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

    # Iterative longest remaining height (safe on n >= 2500 chains).
    height_memo: Dict[str, int] = {}
    outdeg_rem = {u: len(rdeps[u]) for u in nodes}
    stk = [u for u in nodes if outdeg_rem[u] == 0]
    while stk:
        u = stk.pop()
        height_memo[u] = 0 if not rdeps[u] else 1 + max(height_memo[nxt] for nxt in rdeps[u])
        for p in dep_map[u]:
            outdeg_rem[p] -= 1
            if outdeg_rem[p] == 0:
                stk.append(p)

    cone_of = _compute_cone_ids(nodes, dep_map)
    indeg = {u: len(dep_map[u]) for u in nodes}
    ready: Set[str] = {u for u in nodes if indeg[u] == 0}
    scheduled: Set[str] = set()
    last_consumer_remaining: Dict[str, int] = {u: len(rdeps[u]) for u in nodes}

    cone_members: Dict[str, List[str]] = {}
    for u in nodes:
        cone_members.setdefault(cone_of[u], []).append(u)
    remaining_in_cone: Dict[str, int] = {c: len(ms) for c, ms in cone_members.items()}

    # Precompute cone roots (unscheduled dependencies needed to unlock each cone).
    cone_roots: Dict[str, List[str]] = {}
    for c, ms in cone_members.items():
        ms_set = set(ms)
        ext = sorted({d for u in ms for d in dep_map[u] if d not in ms_set})
        cone_roots[c] = ext

    chunks: List[List[str]] = []
    cur_chunk: List[str] = []
    cur_bytes = 0
    cur_chunk_set: Set[str] = set()
    node_to_chunk: Dict[str, int] = {}

    def _finish_chunk() -> None:
        nonlocal cur_chunk, cur_bytes, cur_chunk_set
        if cur_chunk:
            cidx = len(chunks)
            for v in cur_chunk:
                node_to_chunk[v] = cidx
            chunks.append(cur_chunk)
            cur_chunk = []
            cur_bytes = 0
            cur_chunk_set = set()

    def _emit(u: str) -> None:
        nonlocal cur_bytes
        sz = node_size[u]
        if cur_chunk and cur_bytes + sz > max_chunk_bytes:
            _finish_chunk()
        cur_chunk.append(u)
        cur_chunk_set.add(u)
        cur_bytes += sz
        if sz > max_chunk_bytes:
            _finish_chunk()
        ready.discard(u)
        scheduled.add(u)
        remaining_in_cone[cone_of[u]] -= 1
        for d in dep_map[u]:
            last_consumer_remaining[d] -= 1
        for nxt in rdeps[u]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0 and nxt not in scheduled:
                ready.add(nxt)

    def _unscheduled_prereq_bytes(target_cone: str) -> Tuple[int, int]:
        # Count unscheduled transitive prereqs outside scheduled set (lazy demand!)
        seen: Set[str] = set()
        stack = [u for u in cone_roots[target_cone] if u not in scheduled]
        while stack:
            x = stack.pop()
            if x in seen or x in scheduled:
                continue
            seen.add(x)
            for d in dep_map[x]:
                if d not in scheduled and d not in seen:
                    stack.append(d)
        return sum(node_size[x] for x in seen), len(seen)

    def _pick_next_cone() -> str | None:
        active = [c for c, rem in remaining_in_cone.items() if rem > 0]
        if not active:
            return None
        # Prefer cones already partially ready and requiring fewest unscheduled prereq bytes.
        # Ties broken strictly by structural counts + deterministic sorted cone key.
        best_c = None
        best_key = None
        for c in sorted(active):
            p_bytes, p_cnt = _unscheduled_prereq_bytes(c)
            ready_in_c = sum(1 for u in ready if cone_of[u] == c)
            key = (0 if p_cnt == 0 else 1, p_bytes, -ready_in_c, remaining_in_cone[c], c)
            if best_key is None or key < best_key:
                best_key = key
                best_c = c
        return best_c

    def _needed_for_cone(c: str) -> Set[str]:
        # Return ready nodes inside c or transitive unscheduled ancestors of c's members.
        need: Set[str] = set()
        stack = [u for u in cone_members[c] if u not in scheduled]
        while stack:
            x = stack.pop()
            if x in need or x in scheduled:
                continue
            need.add(x)
            for d in dep_map[x]:
                if d not in scheduled and d not in need:
                    stack.append(d)
        return need & ready

    total = len(nodes)
    while len(scheduled) < total:
        # Opportunistically emit any ready node that kills an already-live chunk/root cleanly,
        # or fits immediately inside the active cone without upfront prefix chunk creation.
        c = _pick_next_cone()
        if c is None:
            raise RuntimeError("No remaining cone while nodes remain unscheduled")
        cand = _needed_for_cone(c)
        if not cand:
            cand = set(ready)
        if not cand:
            raise RuntimeError("Cycle detected or deadlocked DAG")

        def _node_priority(u: str) -> Tuple[int, int, int, int, int, str]:
            sz = node_size[u]
            fits = 0 if (not cur_chunk or cur_bytes + sz <= max_chunk_bytes) else 1
            kills = sum(1 for d in dep_map[u] if last_consumer_remaining[d] == 1)
            in_same_cone = 0 if cone_of[u] == c else 1
            # Strictly topological structural tie-breaker (no lexicographic node-name reliance).
            return (fits, in_same_cone, -kills, -height_memo[u], sz, u)

        nxt = min(cand, key=_node_priority)
        _emit(nxt)

    _finish_chunk()

    cross_edges = 0
    chunk_adj: Dict[int, Set[int]] = {i: set() for i in range(len(chunks))}
    for u, ds in dep_map.items():
        cu = node_to_chunk[u]
        for d in ds:
            cd = node_to_chunk[d]
            if cd != cu:
                cross_edges += 1
                chunk_adj[cd].add(cu)

    # Iterative Hasse reduction of chunk DAG.
    hasse_edges = 0
    for src in range(len(chunks)):
        direct = chunk_adj[src]
        if not direct:
            continue
        indirect: Set[int] = set()
        for mid in direct:
            stk2 = list(chunk_adj[mid])
            while stk2:
                x = stk2.pop()
                if x not in indirect:
                    indirect.add(x)
                    stk2.extend(chunk_adj[x])
        hasse_edges += sum(1 for dst in direct if dst not in indirect)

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
