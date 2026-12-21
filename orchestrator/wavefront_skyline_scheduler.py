"""Cycle 2: Wavefront Cone-Clustering Proof DAG Scheduler & Hasse Reduction.

Clean Python port of the DAG optimization algorithm from
`makai891124-prog/goldbach-verified-lean4-proofs/tools/goldbach_ci_optimizer.py`
(`wavefront_pack_dag` + `compute_hasse_redundant_edges`), adapted for multi-lemma Lean
skyline proof scheduling without touching any external repository.
"""

from __future__ import annotations

import hashlib
import heapq
import json
from collections import deque
from typing import Any, Dict, List, Mapping, Set, Tuple


def _require_nonneg_int(val: Any, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
        raise ValueError(f"{label} must be a non-bool integer >= 0, got {val!r}")
    return val


def _require_pos_int(val: Any, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val <= 0:
        raise ValueError(f"{label} must be a non-bool integer > 0, got {val!r}")
    return val


def _validate_dag(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
) -> Tuple[List[str], Dict[str, Set[str]], Dict[str, Set[str]], Dict[str, int]]:
    nodes = sorted(set(deps.keys()) | set(sizes.keys()))
    dep_map: Dict[str, Set[str]] = {u: set() for u in nodes}
    rdeps: Dict[str, Set[str]] = {u: set() for u in nodes}
    for u, ds in deps.items():
        if not isinstance(ds, (list, tuple, set, frozenset)):
            raise ValueError(f"Dependencies for {u!r} must be a collection of node names, got {ds!r}")
        for d in ds:
            if d == u:
                raise ValueError(f"Self-loop detected at node {u!r}")
            if d not in dep_map:
                dep_map[d] = set()
                rdeps[d] = set()
            dep_map[u].add(d)
            rdeps[d].add(u)
    nodes = sorted(dep_map.keys())
    node_size = {u: _require_nonneg_int(sizes.get(u, 0), f"size for node {u!r}") for u in nodes}
    # Kahn cycle check using O(1) deque popleft
    indeg = {u: len(dep_map[u]) for u in nodes}
    ready = deque(sorted(u for u in nodes if indeg[u] == 0))
    visited = 0
    while ready:
        u = ready.popleft()
        visited += 1
        for nxt in sorted(rdeps[u]):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)
    if visited != len(nodes):
        raise ValueError("Cycle detected in proof dependency graph")
    return nodes, dep_map, rdeps, node_size


def compute_bottom_levels(deps: Mapping[str, List[str]], sizes: Mapping[str, int]) -> Dict[str, int]:
    """Compute critical-path bottom-level iteratively (safe for deep 10k-node DAG chains)."""
    nodes, dep_map, rdeps, _ = _validate_dag(deps, sizes)
    # Reverse Kahn ordering from leaves (out-degree 0 in rdeps) back to roots
    outdeg = {u: len(rdeps[u]) for u in nodes}
    stack = [u for u in nodes if outdeg[u] == 0]
    memo: Dict[str, int] = {}
    while stack:
        u = stack.pop()
        if not rdeps[u]:
            memo[u] = 1
        else:
            memo[u] = 1 + max(memo[c] for c in rdeps[u])
        for p in dep_map[u]:
            outdeg[p] -= 1
            if outdeg[p] == 0:
                stack.append(p)
    return memo


def compute_hasse_redundant_edges(chunk_deps: Mapping[str, Set[str]]) -> List[Tuple[str, str]]:
    """Identify transitively redundant chunk import edges (validates acyclicity first)."""
    _validate_dag({u: sorted(ds) for u, ds in chunk_deps.items()}, {})
    nodes = sorted(chunk_deps.keys())
    reach_cache: Dict[str, Set[str]] = {}

    def _reach(u: str) -> Set[str]:
        if u in reach_cache:
            return reach_cache[u]
        seen: Set[str] = set()
        stack = list(chunk_deps.get(u, ()))
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                stack.extend(chunk_deps.get(x, ()))
        reach_cache[u] = seen
        return seen

    redundant: List[Tuple[str, str]] = []
    for u in nodes:
        ds = sorted(chunk_deps.get(u, ()))
        for d in ds:
            if any(other != d and d in _reach(other) for other in ds):
                redundant.append((u, d))
    return redundant


def wavefront_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    *,
    max_chunk_bytes: int = 12000,
    micro_root_bytes: int = 600,
) -> Dict[str, Any]:
    """Pack a proof DAG into dependency-closed chunks maximizing wavefront cone cohesion."""
    limit = _require_pos_int(max_chunk_bytes, "max_chunk_bytes")
    micro_limit = _require_nonneg_int(micro_root_bytes, "micro_root_bytes")
    nodes, dep_map, rdeps, node_size = _validate_dag(deps, sizes)
    oversized = [u for u in nodes if node_size[u] > limit]
    if oversized:
        raise ValueError(f"Nodes exceed max_chunk_bytes={limit}: {oversized[:5]}")
    blvl = compute_bottom_levels(deps, sizes)

    assigned: Set[str] = set()
    chunks: List[List[str]] = []

    # Separate tiny dependency-free micro-roots into chunk 0 for fast parallel fan-out.
    micro_roots = sorted(
        u for u in nodes if not dep_map[u] and node_size[u] <= micro_limit
    )
    if micro_roots:
        cur: List[str] = []
        cur_bytes = 0
        for u in micro_roots:
            if cur and cur_bytes + node_size[u] > limit:
                chunks.append(cur)
                assigned.update(cur)
                cur = []
                cur_bytes = 0
            cur.append(u)
            cur_bytes += node_size[u]
        if cur:
            chunks.append(cur)
            assigned.update(cur)

    # Track remaining unsatisfied dependency counts globally for O(1) readiness updates.
    rem_deps = {u: len(dep_map[u] - assigned) for u in nodes if u not in assigned}
    while len(assigned) < len(nodes):
        ready = [u for u in rem_deps if rem_deps[u] == 0]
        # Critical-path-first skyline seed ordering
        ready.sort(key=lambda u: (-blvl[u], node_size[u], u))
        seed = ready[0]
        c_list = [seed]
        c_set = {seed}
        c_bytes = node_size[seed]
        chunk_dep_hits: Dict[str, int] = {}
        rem_in_chunk: Dict[str, int] = dict(rem_deps)
        del rem_in_chunk[seed]
        cand_ready: Set[str] = {u for u in ready if u != seed}
        for nxt_dep in rdeps[seed]:
            if nxt_dep in rem_in_chunk:
                rem_in_chunk[nxt_dep] -= 1
                chunk_dep_hits[nxt_dep] = chunk_dep_hits.get(nxt_dep, 0) + 1
                if rem_in_chunk[nxt_dep] == 0:
                    cand_ready.add(nxt_dep)

        while cand_ready:
            fit = [u for u in cand_ready if c_bytes + node_size[u] <= limit]
            if not fit:
                break
            fit.sort(
                key=lambda u: (
                    -chunk_dep_hits.get(u, 0),
                    -blvl[u],
                    node_size[u],
                    u,
                )
            )
            nxt = fit[0]
            cand_ready.remove(nxt)
            del rem_in_chunk[nxt]
            c_list.append(nxt)
            c_set.add(nxt)
            c_bytes += node_size[nxt]
            for child in rdeps[nxt]:
                if child in rem_in_chunk:
                    rem_in_chunk[child] -= 1
                    chunk_dep_hits[child] = chunk_dep_hits.get(child, 0) + 1
                    if rem_in_chunk[child] == 0:
                        cand_ready.add(child)

        chunks.append(c_list)
        assigned.update(c_set)
        for u in c_set:
            rem_deps.pop(u, None)
            for child in rdeps[u]:
                if child in rem_deps:
                    rem_deps[child] -= 1

    return _summarize_packing("wavefront_skyline_pack", chunks, dep_map, node_size)


def naive_lex_topo_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    *,
    max_chunk_bytes: int = 12000,
) -> Dict[str, Any]:
    """Baseline lexicographic topological bin packer for controlled comparison."""
    limit = _require_pos_int(max_chunk_bytes, "max_chunk_bytes")
    nodes, dep_map, rdeps, node_size = _validate_dag(deps, sizes)
    oversized = [u for u in nodes if node_size[u] > limit]
    if oversized:
        raise ValueError(f"Nodes exceed max_chunk_bytes={limit}: {oversized[:5]}")
    indeg = {u: len(dep_map[u]) for u in nodes}
    heap = [u for u in nodes if indeg[u] == 0]
    heapq.heapify(heap)
    topo: List[str] = []
    while heap:
        u = heapq.heappop(heap)
        topo.append(u)
        for c in rdeps[u]:
            indeg[c] -= 1
            if indeg[c] == 0:
                heapq.heappush(heap, c)

    chunks: List[List[str]] = []
    cur: List[str] = []
    cur_b = 0
    for u in topo:
        if cur and cur_b + node_size[u] > limit:
            chunks.append(cur)
            cur = []
            cur_b = 0
        cur.append(u)
        cur_b += node_size[u]
    if cur:
        chunks.append(cur)
    return _summarize_packing("naive_lex_topo_pack", chunks, dep_map, node_size)


def _summarize_packing(
    method: str,
    chunks: List[List[str]],
    dep_map: Mapping[str, Set[str]],
    node_size: Mapping[str, int],
) -> Dict[str, Any]:
    owner: Dict[str, str] = {}
    chunk_sizes: Dict[str, int] = {}
    for idx, ch in enumerate(chunks):
        cid = f"chunk_{idx:02d}"
        chunk_sizes[cid] = sum(node_size[u] for u in ch)
        for u in ch:
            owner[u] = cid

    chunk_deps: Dict[str, Set[str]] = {f"chunk_{i:02d}": set() for i in range(len(chunks))}
    cross_node_edges = 0
    intra_node_edges = 0
    for u, ds in dep_map.items():
        cu = owner[u]
        for d in ds:
            cd = owner[d]
            if cu == cd:
                intra_node_edges += 1
            else:
                cross_node_edges += 1
                chunk_deps[cu].add(cd)

    raw_chunk_edges = sum(len(ds) for ds in chunk_deps.values())
    redundant = compute_hasse_redundant_edges(chunk_deps)
    out = {
        "method": method,
        "chunk_count": len(chunks),
        "chunks": chunks,
        "chunk_bytes": chunk_sizes,
        "intra_chunk_edges": intra_node_edges,
        "cross_chunk_node_edges": cross_node_edges,
        "raw_chunk_import_edges": raw_chunk_edges,
        "hasse_redundant_edges_pruned": len(redundant),
        "minimal_hasse_chunk_edges": raw_chunk_edges - len(redundant),
    }
    out["receipt_sha256"] = hashlib.sha256(
        json.dumps(out, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return out


def run_wavefront_benchmark(max_chunk_bytes: int = 12000) -> Dict[str, Any]:
    """Deterministic multi-branch proof DAG benchmark comparing wavefront vs naive packing."""
    # Two deep parallel theorem cones (A: dual envelope, B: non-abelian holonomy) + shared micro-roots
    deps = {
        "r0": [],
        "r1": [],
        "r2": [],
        "a1": ["r0"],
        "a2": ["a1", "r1"],
        "a3": ["a2"],
        "a4": ["a2", "a3"],
        "b1": ["r1"],
        "b2": ["b1", "r2"],
        "b3": ["b2"],
        "b4": ["b2", "b3"],
        "c1": ["r0", "r2"],
        "c2": ["c1", "a1"],
        "top": ["a4", "b4", "c2"],
    }
    sizes = {
        "r0": 400,
        "r1": 400,
        "r2": 400,
        "a1": 2800,
        "a2": 3200,
        "a3": 3100,
        "a4": 2600,
        "b1": 2800,
        "b2": 3200,
        "b3": 3100,
        "b4": 2600,
        "c1": 3400,
        "c2": 3400,
        "top": 2500,
    }
    wf = wavefront_skyline_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)
    nv = naive_lex_topo_pack(deps, sizes, max_chunk_bytes=max_chunk_bytes)
    return {
        "wavefront": wf,
        "naive": nv,
        "cross_chunk_node_edge_reduction": nv["cross_chunk_node_edges"] - wf["cross_chunk_node_edges"],
        "minimal_hasse_edge_reduction": nv["minimal_hasse_chunk_edges"] - wf["minimal_hasse_chunk_edges"],
    }
