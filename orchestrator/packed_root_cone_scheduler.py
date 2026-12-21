"""Phase 15 / Cycle 6: Packed-Root Cone-Locality Streaming Wavefront Scheduler.

Directly addresses Phase 14's honest negative finding on `500node_12cone`, where
`lazy_root_cone_skyline_pack` produced 55 vs 33 chunks (and +75,145 B peak RAM vs
`naive_lex_topo_pack` on `cap24000`) because of:
  1. Premature cross-cone chunk flushes whenever the next picked node had zero parents
     in `cur_chunk` and belonged to a different cone;
  2. Half-empty micro-root opening fragments across cones.

`packed_root_cone_skyline_pack`:
  - Stage 1: Compacts shared zero-indegree micro-roots (`outdeg >= 2` or
    `size <= max_chunk_bytes // 4`) upfront into tightly packed prefix chunk(s);
  - Stage 2: Streams remaining nodes by lazy cone-closure demand order with **zero
    premature cross-cone chunk flushes** (flushing only when `cur_chunk` is full for
    every `demand_ready` node, while handling oversized single nodes safely).

Also adds `build_1000node_16cone_dag()`, deterministic adversarially shuffled node-name
relabeling (to test whether `naive_lex_topo_pack`'s Cycle 5 advantage depends on
lexicographic naming), and a controlled 5-way x 16-config sweep.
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
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)
from orchestrator.wavefront_skyline_scheduler import (
    naive_lex_topo_pack,
    wavefront_skyline_pack,
)


def packed_root_cone_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
) -> Dict[str, Any]:
    """Compact shared micro-roots upfront, then stream lazy cone closures with zero premature flushes."""
    nodes, dep_map_sets, _rdeps_sets, node_size = _validate_inputs(deps, sizes, max_chunk_bytes)
    if not nodes:
        return {
            "method": "packed_root_cone_skyline_pack",
            "chunks": [],
            "cross_chunk_node_edges": 0,
            "minimal_hasse_chunk_edges": 0,
            "compacted_micro_roots": 0,
        }

    dep_map: Dict[str, List[str]] = {u: sorted(dep_map_sets[u]) for u in nodes}
    rdeps: Dict[str, List[str]] = {u: [] for u in nodes}
    for u, ds in dep_map.items():
        for d in ds:
            rdeps[d].append(u)

    # Iterative longest remaining height (safe on deep chains).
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
    started_cone: Dict[str, bool] = {c: False for c in cone_members}

    chunks: List[List[str]] = []
    cur_chunk: List[str] = []
    cur_bytes = 0
    cur_chunk_set: Set[str] = set()

    def _finish_chunk() -> None:
        nonlocal cur_chunk, cur_bytes, cur_chunk_set
        if cur_chunk:
            chunks.append(cur_chunk)
            cur_chunk = []
            cur_bytes = 0
            cur_chunk_set = set()

    def _mark_scheduled(u: str) -> None:
        ready.remove(u)
        scheduled.add(u)
        c_u = cone_of[u]
        remaining_in_cone[c_u] -= 1
        started_cone[c_u] = True
        for d in dep_map[u]:
            last_consumer_remaining[d] -= 1
        for nxt in rdeps[u]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.add(nxt)

    # Stage 1: Compact shared zero-indegree micro-roots tightly into prefix chunk(s).
    micro_threshold = max_chunk_bytes // 4
    micro_roots = sorted(
        (u for u in list(ready) if len(rdeps[u]) >= 2 or node_size[u] <= micro_threshold),
        key=lambda u: (node_size[u], -len(rdeps[u]), u),
    )
    compacted_micro_roots = 0
    for u in micro_roots:
        if u not in ready:
            continue
        sz = node_size[u]
        if sz > max_chunk_bytes:
            _finish_chunk()
            chunks.append([u])
            _mark_scheduled(u)
            compacted_micro_roots += 1
            continue
        if cur_chunk and cur_bytes + sz > max_chunk_bytes:
            _finish_chunk()
        cur_chunk.append(u)
        cur_bytes += sz
        cur_chunk_set.add(u)
        _mark_scheduled(u)
        compacted_micro_roots += 1

    def _unscheduled_prereqs(target_cone: str) -> Set[str]:
        needed: Set[str] = set()
        stack = [u for u in cone_members[target_cone] if u not in scheduled]
        while stack:
            cur = stack.pop()
            if cur in needed or cur in scheduled:
                continue
            needed.add(cur)
            for p in dep_map[cur]:
                if p not in scheduled and p not in needed:
                    stack.append(p)
        return needed

    def _eviction_gain(u: str) -> int:
        return sum(1 for d in dep_map[u] if last_consumer_remaining[d] == 1)

    def _pick_next_target_cone() -> str:
        candidates = [c for c, rem in remaining_in_cone.items() if rem > 0]
        non_root_cands = [
            c for c in candidates
            if any(dep_map[u] for u in cone_members[c] if u not in scheduled)
        ]
        pool = non_root_cands if non_root_cands else candidates

        def _rank(c: str) -> Tuple[int, int, int, int, str]:
            closure = _unscheduled_prereqs(c)
            foreign_cost = sum(node_size[u] for u in closure if cone_of[u] != c)
            ready_now = 0 if any(u in ready for u in closure) else 1
            return (
                ready_now,
                0 if started_cone[c] else 1,
                foreign_cost,
                len(closure),
                c,
            )

        return min(pool, key=_rank)

    active_cone: str | None = None
    active_demand: Set[str] = set()

    # Stage 2: Stream cone closures tightly with ZERO premature cross-cone chunk flushes.
    while ready:
        if active_cone is None or remaining_in_cone[active_cone] == 0:
            active_cone = _pick_next_target_cone()
            active_demand = _unscheduled_prereqs(active_cone)

        demand_ready = [u for u in ready if u in active_demand]
        if not demand_ready:
            active_cone = _pick_next_target_cone()
            active_demand = _unscheduled_prereqs(active_cone)
            demand_ready = [u for u in ready if u in active_demand] or list(ready)

        fitting = [u for u in demand_ready if cur_bytes + node_size[u] <= max_chunk_bytes]
        if cur_chunk and not fitting:
            _finish_chunk()
            fitting = demand_ready
        elif not cur_chunk and not fitting:
            fitting = demand_ready

        pick = max(
            fitting,
            key=lambda u: (
                sum(1 for d in dep_map[u] if d in cur_chunk_set),
                1 if cone_of[u] == active_cone else 0,
                _eviction_gain(u),
                -sum(1 for nxt in rdeps[u] if nxt not in active_demand),
                height_memo[u],
                u,
            ),
        )

        if not cur_chunk and node_size[pick] > max_chunk_bytes:
            chunks.append([pick])
        else:
            cur_chunk.append(pick)
            cur_bytes += node_size[pick]
            cur_chunk_set.add(pick)

        active_demand.discard(pick)
        _mark_scheduled(pick)

    _finish_chunk()
    cross_edges, hasse_edges = _compute_hasse_edges(chunks, dep_map)
    return {
        "method": "packed_root_cone_skyline_pack",
        "chunks": chunks,
        "cross_chunk_node_edges": cross_edges,
        "minimal_hasse_chunk_edges": hasse_edges,
        "compacted_micro_roots": compacted_micro_roots,
    }


def build_1000node_16cone_dag() -> Tuple[Dict[str, List[str]], Dict[str, int]]:
    """Deterministic 1000-node 16-cone heterogeneous DAG (32 micro-roots + 16x59 cones + 24 apex)."""
    deps: Dict[str, List[str]] = {}
    sizes: Dict[str, int] = {}

    for r in range(32):
        nid = f"r{r:02d}"
        deps[nid] = []
        sizes[nid] = 240 + (r % 6) * 75

    labels = (
        "env", "hol", "abel", "oct", "lte", "qec", "mat3", "mbf",
        "spec", "dirac", "fsg", "mahler", "thorp", "sk", "fred", "rep",
    )
    cone_tops: List[str] = []
    for ci, lbl in enumerate(labels):
        ra = f"r{ci:02d}"
        rb = f"r{(ci + 7) % 32:02d}"
        rc = f"r{(ci + 19) % 32:02d}"
        prev: List[str] = []
        for k in range(59):
            nid = f"c{ci:02d}_{lbl}_{k:02d}"
            if k == 0:
                deps[nid] = [ra, rb]
            elif k < 3:
                deps[nid] = [ra, rc] if k == 2 else [rb]
            elif k < 30:
                node_deps = [f"c{ci:02d}_{lbl}_{k - 3:02d}", f"c{ci:02d}_{lbl}_{k - 2:02d}"]
                if k == 14 and ci > 0:
                    node_deps.append(f"c{ci - 1:02d}_{labels[ci - 1]}_09")
                deps[nid] = node_deps
            else:
                node_deps = [f"c{ci:02d}_{lbl}_{k - 4:02d}", f"c{ci:02d}_{lbl}_{k - 3:02d}"]
                if k == 41 and ci >= 2:
                    node_deps.append(f"c{ci - 2:02d}_{labels[ci - 2]}_21")
                deps[nid] = node_deps
            sizes[nid] = 880 + ((ci * 41 + k * 67) % 1350)
            prev.append(nid)
        cone_tops.append(prev[-1])

    # 24 synthesis/apex nodes (32 + 944 + 24 = 1000 exactly)
    for g in range(8):
        nid = f"syn_g{g:02d}"
        deps[nid] = cone_tops[2 * g : 2 * g + 2]
        sizes[nid] = 1900 + g * 80
    for m in range(8):
        nid = f"mid_m{m:02d}"
        deps[nid] = [f"syn_g{m:02d}", f"syn_g{(m + 3) % 8:02d}"]
        sizes[nid] = 2200 + m * 70
    for t in range(4):
        nid = f"tier_t{t:02d}"
        deps[nid] = [f"mid_m{2 * t:02d}", f"mid_m{2 * t + 1:02d}"]
        sizes[nid] = 2500 + t * 90
    deps["top_l"] = ["tier_t00", "tier_t01"]
    sizes["top_l"] = 2700
    deps["top_r"] = ["tier_t02", "tier_t03"]
    sizes["top_r"] = 2750
    deps["meta_check"] = ["top_l", "top_r", "syn_g00"]
    sizes["meta_check"] = 2800
    deps["final_audit"] = ["meta_check", "top_r"]
    sizes["final_audit"] = 2900

    assert len(deps) == 1000 and len(sizes) == 1000
    return deps, sizes


def relabel_dag_shuffled_names(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    seed: str = "phase15_adv_shuffle_v1",
) -> Tuple[Dict[str, List[str]], Dict[str, int]]:
    """Deterministically relabel all nodes with hash-scrambled names to defeat lexicographic luck."""
    if type(seed) is not str:
        raise ValueError(f"seed must be exact str, got {type(seed).__name__}")
    nodes, dep_map, _rdeps_sets, node_size = _validate_inputs(deps, sizes, 1)
    mapping: Dict[str, str] = {}
    for u in sorted(nodes):
        digest = hashlib.sha256(f"{seed}:{u}".encode("utf-8")).hexdigest()[:10]
        mapping[u] = f"n_{digest}"
    if len(set(mapping.values())) != len(nodes):
        raise RuntimeError("Hash collision during relabeling")
    new_deps = {mapping[u]: sorted(mapping[d] for d in dep_map[u]) for u in nodes}
    new_sizes = {mapping[u]: node_size[u] for u in nodes}
    return new_deps, new_sizes


def _run_5way_config(
    name: str, deps: Dict[str, List[str]], sizes: Dict[str, int], max_chunk_bytes: int, shuffled: bool
) -> Dict[str, Any]:
    wf = simulate_streaming_wavefront_liveness(deps, sizes, wavefront_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    nv = simulate_streaming_wavefront_liveness(deps, sizes, naive_lex_topo_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    ca = simulate_streaming_wavefront_liveness(deps, sizes, cone_aware_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    lz = simulate_streaming_wavefront_liveness(deps, sizes, lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    pk = simulate_streaming_wavefront_liveness(deps, sizes, packed_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    return {
        "name": name,
        "dag_nodes": len(deps),
        "dag_edges": sum(len(ds) for ds in deps.values()),
        "max_chunk_bytes": max_chunk_bytes,
        "shuffled_names": shuffled,
        "wavefront_skyline": wf,
        "naive_lex_topo": nv,
        "cone_aware_skyline": ca,
        "lazy_root_cone_skyline": lz,
        "packed_root_cone_skyline": pk,
        "deltas": {
            "packed_minus_wavefront_peak_bytes": pk["peak_resident_bytes"] - wf["peak_resident_bytes"],
            "packed_minus_naive_peak_bytes": pk["peak_resident_bytes"] - nv["peak_resident_bytes"],
            "packed_minus_cone_aware_peak_bytes": pk["peak_resident_bytes"] - ca["peak_resident_bytes"],
            "packed_minus_lazy_peak_bytes": pk["peak_resident_bytes"] - lz["peak_resident_bytes"],
            "packed_minus_naive_cross_edges": pk["cross_chunk_node_edges"] - nv["cross_chunk_node_edges"],
            "packed_minus_lazy_cross_edges": pk["cross_chunk_node_edges"] - lz["cross_chunk_node_edges"],
            "packed_minus_lazy_chunks": pk["chunk_count"] - lz["chunk_count"],
            "packed_minus_naive_chunks": pk["chunk_count"] - nv["chunk_count"],
        },
    }


def run_phase15_packed_root_cone_benchmark() -> Dict[str, Any]:
    """Run controlled 5-way x 16-config sweep ({100,200,500,1000} x {8000,12000,24000} + 4 shuffled cap12000)."""
    dags = [
        ("100node_5cone", *build_100node_multicone_dag()),
        ("200node_8cone", *build_200node_8cone_dag()),
        ("500node_12cone", *build_500node_12cone_dag()),
        ("1000node_16cone", *build_1000node_16cone_dag()),
    ]
    chunk_budgets = (8000, 12000, 24000)
    configs: List[Dict[str, Any]] = []
    for dag_name, deps, sizes in dags:
        for cap in chunk_budgets:
            configs.append(_run_5way_config(f"{dag_name}_cap{cap}", deps, sizes, cap, shuffled=False))
    for dag_name, deps, sizes in dags:
        sdeps, ssizes = relabel_dag_shuffled_names(deps, sizes)
        configs.append(_run_5way_config(f"{dag_name}_shuffled_cap12000", sdeps, ssizes, 12000, shuffled=True))

    summary = {
        "packed_lower_peak_than_wavefront": sum(1 for c in configs if c["deltas"]["packed_minus_wavefront_peak_bytes"] < 0),
        "packed_lower_peak_than_naive": sum(1 for c in configs if c["deltas"]["packed_minus_naive_peak_bytes"] < 0),
        "packed_lower_peak_than_cone_aware": sum(1 for c in configs if c["deltas"]["packed_minus_cone_aware_peak_bytes"] < 0),
        "packed_lower_peak_than_lazy": sum(1 for c in configs if c["deltas"]["packed_minus_lazy_peak_bytes"] < 0),
        "packed_fewer_cross_edges_than_naive": sum(1 for c in configs if c["deltas"]["packed_minus_naive_cross_edges"] < 0),
        "packed_fewer_or_equal_chunks_than_lazy": sum(1 for c in configs if c["deltas"]["packed_minus_lazy_chunks"] <= 0),
        "shuffled_packed_lower_peak_than_naive": sum(1 for c in configs if c["shuffled_names"] and c["deltas"]["packed_minus_naive_peak_bytes"] < 0),
        "shuffled_packed_fewer_cross_edges_than_naive": sum(1 for c in configs if c["shuffled_names"] and c["deltas"]["packed_minus_naive_cross_edges"] < 0),
        "lowest_peak_of_all_5": sum(
            1 for c in configs
            if c["packed_root_cone_skyline"]["peak_resident_bytes"] == min(
                c["wavefront_skyline"]["peak_resident_bytes"],
                c["naive_lex_topo"]["peak_resident_bytes"],
                c["cone_aware_skyline"]["peak_resident_bytes"],
                c["lazy_root_cone_skyline"]["peak_resident_bytes"],
                c["packed_root_cone_skyline"]["peak_resident_bytes"],
            )
        ),
    }

    payload = {
        "schema": "phase15_packed_root_cone_benchmark.v1",
        "total_configs": len(configs),
        "dag_sizes": [100, 200, 500, 1000],
        "chunk_budgets": list(chunk_budgets),
        "shuffled_configs": 4,
        "summary_counts": summary,
        "configs": configs,
        "honest_note": (
            "Negative deltas mean packed_root_cone_skyline is strictly lower. ALL wins AND losses across "
            "all 16 configurations (including 4 hash-scrambled name runs) are reported without selective pruning."
        ),
    }
    payload["receipt_sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return payload
