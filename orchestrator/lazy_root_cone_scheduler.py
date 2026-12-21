"""Phase 14 / Cycle 5: Lazy-Root Cone-Locality Streaming Wavefront Scheduler.

Directly addresses Phase 13's honest negative finding on the 200-node 8-cone DAG, where
`cone_aware_skyline_pack` still used +24,131 B peak RAM vs `naive_lex_topo_pack` because its
`_cone_score` ranked `is_root` first and eagerly loaded all micro-roots upfront.

`lazy_root_cone_skyline_pack` instead picks the next target cone (prioritizing already-started
cones, then smallest remaining unscheduled cone closure) and **lazily pulls only the unscheduled
transitive prerequisite closure** needed to unlock that cone's ready nodes, keeping unrelated
micro-roots dormant until their first consumer cone opens.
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
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)
from orchestrator.wavefront_skyline_scheduler import (
    _validate_dag,
    compute_hasse_redundant_edges,
    naive_lex_topo_pack,
    wavefront_skyline_pack,
)


def _validate_inputs(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int,
) -> Tuple[List[str], Dict[str, Set[str]], Dict[str, Set[str]], Dict[str, int]]:
    if type(max_chunk_bytes) is not int or max_chunk_bytes <= 0:
        raise ValueError(f"max_chunk_bytes must be a positive exact int, got {max_chunk_bytes!r}")
    if not isinstance(deps, Mapping) or not isinstance(sizes, Mapping):
        raise ValueError("deps and sizes must be mappings")
    for u, sz in sizes.items():
        if type(u) is not str or not u or u != u.strip():
            raise ValueError(f"size node key must be a non-empty trimmed str, got {u!r}")
        if type(sz) is not int or sz < 0:
            raise ValueError(f"size for {u!r} must be a non-negative exact int, got {sz!r}")
    for u, ds in deps.items():
        if type(u) is not str or not u or u != u.strip():
            raise ValueError(f"deps node key must be a non-empty trimmed str, got {u!r}")
        if not isinstance(ds, (list, tuple, set, frozenset)):
            raise ValueError(f"deps[{u!r}] must be a list/tuple/set of node names, got {type(ds).__name__}")
        for d in ds:
            if type(d) is not str or not d or d != d.strip():
                raise ValueError(f"dependency of {u!r} must be a non-empty trimmed str, got {d!r}")
            if d not in deps and d not in sizes:
                raise ValueError(f"Undeclared dependency {d!r} referenced by {u!r}")
    return _validate_dag(deps, sizes)


def _compute_hasse_edges(chunks: List[List[str]], dep_map: Mapping[str, Set[str]]) -> Tuple[int, int]:
    """Compute exact cross-chunk node edges and transitive-reduction Hasse chunk edges via cached helper."""
    owner = {u: f"chunk_{idx:02d}" for idx, ch in enumerate(chunks) for u in ch}
    cross_edges = 0
    chunk_deps: Dict[str, Set[str]] = {f"chunk_{i:02d}": set() for i in range(len(chunks))}
    for u, ds in dep_map.items():
        cu = owner[u]
        for d in ds:
            cd = owner[d]
            if cu != cd:
                cross_edges += 1
                chunk_deps[cu].add(cd)
    redundant = compute_hasse_redundant_edges(chunk_deps)
    return cross_edges, sum(len(ds) for ds in chunk_deps.values()) - len(redundant)


def lazy_root_cone_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
) -> Dict[str, Any]:
    """Pack DAG nodes lazily pulling only unscheduled roots/prereqs required by the active cone."""
    nodes, dep_map, rdeps_set, node_size = _validate_inputs(deps, sizes, max_chunk_bytes)
    if not nodes:
        return {
            "method": "lazy_root_cone_skyline_pack",
            "chunks": [],
            "cross_chunk_node_edges": 0,
            "minimal_hasse_chunk_edges": 0,
        }

    rdeps: Dict[str, List[str]] = {u: sorted(rdeps_set[u]) for u in nodes}
    cone_of = _compute_cone_ids(nodes, dep_map)
    cone_list = sorted(set(cone_of.values()))
    cone_idx: Dict[str, int] = {c: i for i, c in enumerate(cone_list)}
    n_cones = len(cone_list)
    node_cone_i: Dict[str, int] = {u: cone_idx[cone_of[u]] for u in nodes}

    # Single reverse-Kahn pass computes both longest height and descendant-cone bitmask `cone_desc_mask`.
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

    # Incremental per-cone closure counters maintained via `cone_desc_mask` (zero repeated DFS).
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
        # Consider non-root cones first so micro-roots stay dormant until demanded;
        # fall back to any remaining cone (e.g., isolated roots or pure apex).
        candidates = [i for i in range(n_cones) if remaining_in_cone[i] > 0]
        non_root_cands = [i for i in candidates if remaining_nonroot_in_cone[i] > 0]
        pool = non_root_cands if non_root_cands else candidates
        # Rank by: (1) has a ready node now, (2) already started, (3) foreign unscheduled bytes,
        # (4) total unscheduled closure node count, (5) lexicographic cone ID.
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

        # A ready node belongs to active_cone's unscheduled prerequisite closure iff its bitmask includes active_bit.
        demand_ready = [u for u in ready if cone_desc_mask[u] & active_bit]
        if not demand_ready:
            active_cone_i = _pick_next_target_cone()
            active_cone = cone_list[active_cone_i]
            active_bit = 1 << active_cone_i
            demand_ready = [u for u in ready if cone_desc_mask[u] & active_bit] or list(ready)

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
                u,
            ),
        )

        # Flush chunk if switching to an unrelated cone node with zero parents in cur_chunk
        if (
            cur_chunk
            and dep_map[pick]
            and sum(1 for d in dep_map[pick] if d in cur_chunk_set) == 0
            and cone_of[pick] not in cur_chunk_cones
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
        "method": "lazy_root_cone_skyline_pack",
        "chunks": chunks,
        "cross_chunk_node_edges": cross_edges,
        "minimal_hasse_chunk_edges": hasse_edges,
    }


def build_500node_12cone_dag() -> Tuple[Dict[str, List[str]], Dict[str, int]]:
    """Deterministic 500-node 12-cone heterogeneous DAG (20 micro-roots + 12x39 cones + 12 apex)."""
    deps: Dict[str, List[str]] = {}
    sizes: Dict[str, int] = {}

    for r in range(20):
        nid = f"r{r:02d}"
        deps[nid] = []
        sizes[nid] = 280 + (r % 5) * 85

    labels = (
        "env", "hol", "abel", "oct", "lte", "qec",
        "mat3", "mbf", "spec", "dirac", "fsg", "mahler",
    )
    cone_tops: List[str] = []
    for ci, lbl in enumerate(labels):
        ra = f"r{ci:02d}"
        rb = f"r{(ci + 5) % 20:02d}"
        rc = f"r{(ci + 11) % 20:02d}"
        prev: List[str] = []
        for k in range(39):
            nid = f"c{ci:02d}_{lbl}_{k:02d}"
            if k == 0:
                deps[nid] = [ra, rb]
            elif k < 3:
                deps[nid] = [ra, rc] if k == 2 else [rb]
            elif k < 20:
                node_deps = [f"c{ci:02d}_{lbl}_{k - 3:02d}", f"c{ci:02d}_{lbl}_{k - 2:02d}"]
                if k == 11 and ci > 0:
                    node_deps.append(f"c{ci - 1:02d}_{labels[ci - 1]}_06")
                deps[nid] = node_deps
            else:
                node_deps = [f"c{ci:02d}_{lbl}_{k - 4:02d}", f"c{ci:02d}_{lbl}_{k - 3:02d}"]
                if k == 27 and ci >= 2:
                    node_deps.append(f"c{ci - 2:02d}_{labels[ci - 2]}_14")
                deps[nid] = node_deps
            sizes[nid] = 950 + ((ci * 37 + k * 53) % 1250)
            prev.append(nid)
        cone_tops.append(prev[-1])

    # 12 apex/synthesis nodes (20 + 468 + 12 = 500 exactly)
    deps["syn_g0"] = cone_tops[0:3]
    sizes["syn_g0"] = 2000
    deps["syn_g1"] = cone_tops[3:6]
    sizes["syn_g1"] = 2100
    deps["syn_g2"] = cone_tops[6:9]
    sizes["syn_g2"] = 2200
    deps["syn_g3"] = cone_tops[9:12]
    sizes["syn_g3"] = 2300
    deps["mid_a"] = ["syn_g0", "syn_g1"]
    sizes["mid_a"] = 2400
    deps["mid_b"] = ["syn_g1", "syn_g2"]
    sizes["mid_b"] = 2450
    deps["mid_c"] = ["syn_g2", "syn_g3"]
    sizes["mid_c"] = 2500
    deps["mid_d"] = ["syn_g0", "syn_g3"]
    sizes["mid_d"] = 2550
    deps["top_l"] = ["mid_a", "mid_b"]
    sizes["top_l"] = 2600
    deps["top_r"] = ["mid_c", "mid_d"]
    sizes["top_r"] = 2650
    deps["meta_check"] = ["top_l", "top_r", "syn_g0"]
    sizes["meta_check"] = 2700
    deps["final_audit"] = ["meta_check", "top_r"]
    sizes["final_audit"] = 2800

    if len(deps) != 500 or len(sizes) != 500:
        raise RuntimeError(f"Expected 500-node DAG, got deps={len(deps)}, sizes={len(sizes)}")
    return deps, sizes


def _run_4way_config(
    name: str, deps: Dict[str, List[str]], sizes: Dict[str, int], max_chunk_bytes: int
) -> Dict[str, Any]:
    wf = simulate_streaming_wavefront_liveness(deps, sizes, wavefront_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    nv = simulate_streaming_wavefront_liveness(deps, sizes, naive_lex_topo_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    ca = simulate_streaming_wavefront_liveness(deps, sizes, cone_aware_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    lz = simulate_streaming_wavefront_liveness(deps, sizes, lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes))
    return {
        "name": name,
        "dag_nodes": len(deps),
        "dag_edges": sum(len(ds) for ds in deps.values()),
        "max_chunk_bytes": max_chunk_bytes,
        "wavefront_skyline": wf,
        "naive_lex_topo": nv,
        "cone_aware_skyline": ca,
        "lazy_root_cone_skyline": lz,
        "deltas": {
            "lazy_minus_wavefront_peak_bytes": lz["peak_resident_bytes"] - wf["peak_resident_bytes"],
            "lazy_minus_naive_peak_bytes": lz["peak_resident_bytes"] - nv["peak_resident_bytes"],
            "lazy_minus_cone_aware_peak_bytes": lz["peak_resident_bytes"] - ca["peak_resident_bytes"],
            "lazy_minus_wavefront_cross_edges": lz["cross_chunk_node_edges"] - wf["cross_chunk_node_edges"],
            "lazy_minus_naive_cross_edges": lz["cross_chunk_node_edges"] - nv["cross_chunk_node_edges"],
            "lazy_minus_cone_aware_cross_edges": lz["cross_chunk_node_edges"] - ca["cross_chunk_node_edges"],
            "lazy_minus_wavefront_hasse_edges": lz["minimal_hasse_chunk_edges"] - wf["minimal_hasse_chunk_edges"],
            "lazy_minus_naive_hasse_edges": lz["minimal_hasse_chunk_edges"] - nv["minimal_hasse_chunk_edges"],
            "lazy_minus_cone_aware_hasse_edges": lz["minimal_hasse_chunk_edges"] - ca["minimal_hasse_chunk_edges"],
        },
    }


def run_phase14_lazy_root_cone_benchmark() -> Dict[str, Any]:
    """Run controlled 4-way x 9-config sweep across {100, 200, 500} nodes x {8000, 12000, 24000} bytes."""
    dags = [
        ("100node_5cone", *build_100node_multicone_dag()),
        ("200node_8cone", *build_200node_8cone_dag()),
        ("500node_12cone", *build_500node_12cone_dag()),
    ]
    chunk_budgets = (8000, 12000, 24000)
    configs: List[Dict[str, Any]] = []
    wins_vs_wf_peak = 0
    wins_vs_nv_peak = 0
    wins_vs_ca_peak = 0
    wins_vs_nv_cross = 0
    for dag_name, deps, sizes in dags:
        for cap in chunk_budgets:
            cfg = _run_4way_config(f"{dag_name}_cap{cap}", deps, sizes, cap)
            configs.append(cfg)
            if cfg["deltas"]["lazy_minus_wavefront_peak_bytes"] < 0:
                wins_vs_wf_peak += 1
            if cfg["deltas"]["lazy_minus_naive_peak_bytes"] < 0:
                wins_vs_nv_peak += 1
            if cfg["deltas"]["lazy_minus_cone_aware_peak_bytes"] < 0:
                wins_vs_ca_peak += 1
            if cfg["deltas"]["lazy_minus_naive_cross_edges"] < 0:
                wins_vs_nv_cross += 1

    payload = {
        "schema": "phase14_lazy_root_cone_benchmark.v1",
        "total_configs": len(configs),
        "dag_sizes": [100, 200, 500],
        "chunk_budgets": list(chunk_budgets),
        "summary_counts": {
            "lazy_lower_peak_than_wavefront": wins_vs_wf_peak,
            "lazy_lower_peak_than_naive": wins_vs_nv_peak,
            "lazy_lower_peak_than_cone_aware": wins_vs_ca_peak,
            "lazy_fewer_cross_edges_than_naive": wins_vs_nv_cross,
        },
        "configs": configs,
        "honest_note": "Negative deltas mean lazy_root_cone_skyline is strictly lower; ALL positive/negative tradeoffs across all 9 configs are reported without selective pruning.",
    }
    payload["receipt_sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return payload
