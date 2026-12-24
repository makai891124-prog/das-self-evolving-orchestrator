"""Phase 20 / Cycle 11: 50-Seed Power Sweep, Paired Bootstrap 95% CI & Dynamic Consumer-Zero Proxy Scheduler.

Tests static `(θ, Δ)` baselines alongside three **dynamic consumer-zero eviction proxy** policies
on `50` fresh, strictly disjoint seeds `phase20_s21..s70` across `100n / 200n / 500n / 1000n` DAGs
at `cap = 12000` (`200` shuffled configs + `4` canonical configs per policy).

Pre-registered seed splits (pairwise strictly disjoint):
- Train (Phase 18 / Cycle 9): `phase18_s01..s10` (10 seeds)
- Held-out (Phase 19 / Cycle 10): `phase19_s11..s20` (10 seeds)
- Power sweep (Phase 20 / Cycle 11): `phase20_s21..s70` (50 seeds)

Pre-registered success gate (per policy vs `lazy`, evaluated on `phase20_s21..s70`):
- `ci95_peak_upper < 0` on ALL 4 scales AND overall (10,000-resample deterministic paired bootstrap
  over `policy_peak - lazy_peak`), AND
- `chunks_le_lazy >= 48/50` on each scale AND `>= 190/200` overall.

Dynamic consumer-zero proxy modes (all integer-only, zero float64 policy gating, zero bare `assert`s):
- `dyn_dead_evict`: cone-first with `evict_bytes` tie-breaking inside cone demand pool; skips
  unrelated-switch flush when incoming `pick` has `evict_bytes(pick) > 0` (positive-byte immediate
  eviction), else flushes if `cur_bytes * flush_den > flush_num * max_chunk_bytes`.
- `dyn_consumer_disjoint`: cone-first (`cone_of[u] == active_cone` primary, `evict_bytes` secondary
  tie-breaker); on unrelated cone switch, computes `open_unshared` (live nodes in current chunk
  with zero remaining *direct* unscheduled consumers in `cone(pick)`) and flushes when
  `flush_num == 0 or open_unshared * flush_den > flush_num * max_chunk_bytes`.
- `dyn_consumer_t1_4`: global evict-first scan over all fitting ready nodes whenever any fitting
  node has `evict_bytes > 0` (breaking stalled cone locks to drop live bytes immediately); falls
  back to cone-first (or fitting-first when `cone_first=False`) when no immediate fitting eviction
  exists (note: after a capacity flush on an empty chunk, uses `_eviction_count` tie-breaking
  without re-running the global scan); flushes on unrelated cone switch under `θ = 1/4` unless
  `evict_bytes(pick) > 0`.

`points_weight == 0.0` strictly preserved.
"""

from __future__ import annotations

import hashlib
import json
import random
from typing import Any, Dict, List, Mapping, Sequence, Set, Tuple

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
from orchestrator.lifetime_pinning_cone_scheduler import lifetime_pinning_cone_skyline_pack
from orchestrator.packed_root_cone_scheduler import (
    build_1000node_16cone_dag,
    relabel_dag_shuffled_names,
)
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)

TRAIN_SEEDS: Tuple[str, ...] = tuple(f"phase18_s{i:02d}" for i in range(1, 11))
HELDOUT_SEEDS: Tuple[str, ...] = tuple(f"phase19_s{i:02d}" for i in range(11, 21))
POWER_SWEEP_SEEDS: Tuple[str, ...] = tuple(f"phase20_s{i:02d}" for i in range(21, 71))

DYN_MODES: Tuple[str, ...] = ("dyn_dead_evict", "dyn_consumer_disjoint", "dyn_consumer_t1_4")

ALL_POLICIES: Tuple[str, ...] = (
    "lazy",
    "lazy_noflush",
    "theta_1_10",
    "theta_1_4",
    "theta_3_20",
    "pin_1_1_gap2",
    "pin_1_4_gap5",
    "dyn_dead_evict",
    "dyn_consumer_disjoint",
    "dyn_consumer_t1_4",
)

HASH_CONVENTION = "sha256(json.dumps(payload_without_receipt_sha256, sort_keys=True))"


def dynamic_consumer_cone_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
    mode: str = "dyn_dead_evict",
    flush_num: int = 1,
    flush_den: int = 4,
    cone_first: bool = True,
    tie_seed: str | None = None,
) -> Dict[str, Any]:
    """Pack DAG lazily using a dynamic consumer-zero eviction proxy (exact integer arithmetic)."""
    max_chunk_bytes = _req_exact_int(max_chunk_bytes, "max_chunk_bytes", 1, 10**9)
    nodes, dep_map, rdeps_set, node_size = _validate_inputs(deps, sizes, max_chunk_bytes)
    if type(mode) is not str or mode not in DYN_MODES:
        raise ValueError(f"mode must be one of {DYN_MODES}, got {mode!r}")
    flush_den = _req_exact_int(flush_den, "flush_den", 1, 1000)
    flush_num = _req_exact_int(flush_num, "flush_num", 0, flush_den)
    if type(cone_first) is not bool:
        raise ValueError(f"cone_first must be exact bool, got {type(cone_first).__name__}")
    if tie_seed is not None:
        if type(tie_seed) is not str:
            raise ValueError("tie_seed must be str or None")
        if not (1 <= len(tie_seed) <= 256) or tie_seed != tie_seed.strip():
            raise ValueError("tie_seed must be a non-empty trimmed str of len <= 256")

    if not nodes:
        return {
            "method": mode,
            "flush_num": flush_num,
            "flush_den": flush_den,
            "cone_first": cone_first,
            "chunks": [],
            "cross_chunk_node_edges": 0,
            "minimal_hasse_chunk_edges": 0,
            "consumer_flushes": 0,
            "evict_saved_flushes": 0,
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
    scheduled: Set[str] = set()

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
    consumer_flushes = 0
    evict_saved_flushes = 0

    def _finish_chunk() -> None:
        nonlocal cur_chunk, cur_bytes, cur_chunk_set, cur_chunk_cones
        if cur_chunk:
            chunks.append(cur_chunk)
            cur_chunk = []
            cur_bytes = 0
            cur_chunk_set = set()
            cur_chunk_cones = set()

    def _eviction_bytes(u: str) -> int:
        return sum(node_size[d] for d in dep_map[u] if last_consumer_remaining[d] == 1)

    def _eviction_count(u: str) -> int:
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

        pick: str
        if mode == "dyn_consumer_t1_4":
            global_fit_evict = [
                u for u in ready
                if (not cur_chunk or cur_bytes + node_size[u] <= max_chunk_bytes) and _eviction_bytes(u) > 0
            ]
            if global_fit_evict:
                pick = max(
                    global_fit_evict,
                    key=lambda u: (
                        _eviction_bytes(u),
                        1 if cone_of[u] == active_cone else 0,
                        sum(1 for d in dep_map[u] if d in cur_chunk_set),
                        height_memo[u],
                        _tie_key(u),
                    ),
                )
            else:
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
                            _eviction_count(u),
                            -sum(1 for nxt in rdeps[u] if not (cone_desc_mask[nxt] & active_bit)),
                            height_memo[u],
                            _tie_key(u),
                        ),
                    )
                else:
                    pick = max(
                        demand_ready,
                        key=lambda u: (
                            1 if (not cur_chunk or cur_bytes + node_size[u] <= max_chunk_bytes) else 0,
                            1 if cone_of[u] == active_cone else 0,
                            sum(1 for d in dep_map[u] if d in cur_chunk_set),
                            _eviction_count(u),
                            -sum(1 for nxt in rdeps[u] if not (cone_desc_mask[nxt] & active_bit)),
                            height_memo[u],
                            _tie_key(u),
                        ),
                    )
                    if cur_chunk and cur_bytes + node_size[pick] > max_chunk_bytes:
                        _finish_chunk()
        else:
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
                        _eviction_bytes(u),
                        sum(1 for d in dep_map[u] if d in cur_chunk_set),
                        -sum(1 for nxt in rdeps[u] if not (cone_desc_mask[nxt] & active_bit)),
                        height_memo[u],
                        _tie_key(u),
                    ),
                )
            else:
                pick = max(
                    demand_ready,
                    key=lambda u: (
                        1 if (not cur_chunk or cur_bytes + node_size[u] <= max_chunk_bytes) else 0,
                        1 if cone_of[u] == active_cone else 0,
                        _eviction_bytes(u),
                        sum(1 for d in dep_map[u] if d in cur_chunk_set),
                        -sum(1 for nxt in rdeps[u] if not (cone_desc_mask[nxt] & active_bit)),
                        height_memo[u],
                        _tie_key(u),
                    ),
                )
                if cur_chunk and cur_bytes + node_size[pick] > max_chunk_bytes:
                    _finish_chunk()

        pick_evict = _eviction_bytes(pick)
        if (
            cur_chunk
            and dep_map[pick]
            and sum(1 for d in dep_map[pick] if d in cur_chunk_set) == 0
            and cone_of[pick] not in cur_chunk_cones
        ):
            if mode == "dyn_consumer_disjoint":
                pick_ci = node_cone_i[pick]
                open_unshared = sum(
                    node_size[w]
                    for w in cur_chunk_set
                    if last_consumer_remaining[w] > 0
                    and not any(nxt not in scheduled and node_cone_i[nxt] == pick_ci for nxt in rdeps[w])
                )
                if flush_num == 0 or open_unshared * flush_den > flush_num * max_chunk_bytes:
                    consumer_flushes += 1
                    _finish_chunk()
            else:
                would_flush = flush_num == 0 or cur_bytes * flush_den > flush_num * max_chunk_bytes
                if would_flush:
                    if pick_evict > 0:
                        evict_saved_flushes += 1
                    else:
                        consumer_flushes += 1
                        _finish_chunk()

        if not cur_chunk and node_size[pick] > max_chunk_bytes:
            chunks.append([pick])
        else:
            cur_chunk.append(pick)
            cur_bytes += node_size[pick]
            cur_chunk_set.add(pick)
            cur_chunk_cones.add(cone_of[pick])

        ready.remove(pick)
        scheduled.add(pick)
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
        "method": mode,
        "flush_num": flush_num,
        "flush_den": flush_den,
        "cone_first": cone_first,
        "chunks": chunks,
        "cross_chunk_node_edges": cross_edges,
        "minimal_hasse_chunk_edges": hasse_edges,
        "consumer_flushes": consumer_flushes,
        "evict_saved_flushes": evict_saved_flushes,
    }


def _quantile_linear(sorted_vals: Sequence[int], num: int, den: int) -> float:
    if type(sorted_vals) not in (list, tuple) or not (1 <= len(sorted_vals) <= 10000):
        raise ValueError("sorted_vals must be a non-empty list/tuple (len <= 10000) of exact ints")
    prev: int | None = None
    for i, x in enumerate(sorted_vals):
        xi = _req_exact_int(x, f"sorted_vals[{i}]", -(10**18), 10**18)
        if prev is not None and xi < prev:
            raise ValueError("sorted_vals must be sorted in non-decreasing order")
        prev = xi
    den = _req_exact_int(den, "den", 1, 10**6)
    num = _req_exact_int(num, "num", 0, den)
    n = len(sorted_vals)
    pos = (n - 1) * num
    lo = pos // den
    rem = pos % den
    if rem == 0 or lo + 1 >= n:
        return float(sorted_vals[lo])
    num_interp = sorted_vals[lo] * den + (sorted_vals[lo + 1] - sorted_vals[lo]) * rem
    return round(num_interp / den, 2)


def _paired_bootstrap_ci95_exact(
    diffs: Sequence[int],
    n_resamples: int = 10000,
    seed: int = 20261224,
) -> Tuple[Dict[str, Any], int]:
    """Deterministic paired bootstrap 95% CI returning (public_dict, exact_hi_total)."""
    if type(diffs) not in (list, tuple) or not (1 <= len(diffs) <= 10000):
        raise ValueError("diffs must be a non-empty list/tuple (len <= 10000) of exact ints")
    for i, d in enumerate(diffs):
        _req_exact_int(d, f"diffs[{i}]", -(10**18), 10**18)
    n_resamples = _req_exact_int(n_resamples, "n_resamples", 1, 100000)
    seed = _req_exact_int(seed, "seed", 0, 2**63 - 1)
    n = len(diffs)
    rng = random.Random(seed)
    totals: List[int] = []
    # Draw sums of n indices with replacement; sort exact ints and divide once by n.
    for _ in range(n_resamples):
        total = 0
        for _j in range(n):
            total += diffs[rng.randrange(n)]
        totals.append(total)
    totals.sort()
    lo_idx = int(0.025 * (n_resamples - 1))
    hi_idx = int(0.975 * (n_resamples - 1))
    s = sorted(diffs)
    exact_sum = sum(diffs)
    public_dict: Dict[str, Any] = {
        "n": n,
        "sum_diff": exact_sum,
        "mean_diff": round(exact_sum / n, 2),
        "min_diff": s[0],
        "p25_diff": _quantile_linear(s, 1, 4),
        "median_diff": _quantile_linear(s, 1, 2),
        "p75_diff": _quantile_linear(s, 3, 4),
        "p90_diff": _quantile_linear(s, 9, 10),
        "max_diff": s[-1],
        "ci95_lower": round(totals[lo_idx] / n, 2),
        "ci95_upper": round(totals[hi_idx] / n, 2),
        "resamples": n_resamples,
        "bootstrap_seed": seed,
    }
    return public_dict, totals[hi_idx]


def _paired_bootstrap_ci95(
    diffs: Sequence[int],
    n_resamples: int = 10000,
    seed: int = 20261224,
) -> Dict[str, Any]:
    """Deterministic paired bootstrap 95% CI for mean(policy - lazy) using exact integer sums."""
    public_dict, _ = _paired_bootstrap_ci95_exact(diffs, n_resamples=n_resamples, seed=seed)
    return public_dict


def _eval_variant(deps: Mapping[str, List[str]], sizes: Mapping[str, int], plan: Mapping[str, Any]) -> Dict[str, int]:
    sim = simulate_streaming_wavefront_liveness(deps, sizes, plan)
    return {
        "peak_resident_bytes": int(sim["peak_resident_bytes"]),
        "chunks": len(plan["chunks"]),
        "cross_chunk_node_edges": int(plan["cross_chunk_node_edges"]),
    }


def _run_policy(
    policy: str,
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int,
) -> Dict[str, Any]:
    if policy == "lazy":
        return lazy_root_cone_skyline_pack(deps, sizes, max_chunk_bytes)
    if policy == "lazy_noflush":
        return lazy_noflush_cone_skyline_pack(deps, sizes, max_chunk_bytes)
    if policy == "theta_1_10":
        return lifetime_pinning_cone_skyline_pack(deps, sizes, max_chunk_bytes, flush_num=1, flush_den=10, pin_max_gap=None)
    if policy == "theta_1_4":
        return lifetime_pinning_cone_skyline_pack(deps, sizes, max_chunk_bytes, flush_num=1, flush_den=4, pin_max_gap=None)
    if policy == "theta_3_20":
        return lifetime_pinning_cone_skyline_pack(deps, sizes, max_chunk_bytes, flush_num=3, flush_den=20, pin_max_gap=None)
    if policy == "pin_1_1_gap2":
        return lifetime_pinning_cone_skyline_pack(deps, sizes, max_chunk_bytes, flush_num=1, flush_den=1, pin_max_gap=2)
    if policy == "pin_1_4_gap5":
        return lifetime_pinning_cone_skyline_pack(deps, sizes, max_chunk_bytes, flush_num=1, flush_den=4, pin_max_gap=5)
    if policy in DYN_MODES:
        return dynamic_consumer_cone_skyline_pack(
            deps, sizes, max_chunk_bytes, mode=policy, flush_num=1, flush_den=4, cone_first=True
        )
    raise ValueError(f"unknown policy: {policy!r}")


def run_phase20_power_sweep(
    max_chunk_bytes: int = 12000,
    seeds: Sequence[str] | None = None,
    n_resamples: int = 10000,
) -> Dict[str, Any]:
    """Run the 50-seed Phase 20 power sweep with deterministic paired bootstrap 95% CIs."""
    max_chunk_bytes = _req_exact_int(max_chunk_bytes, "max_chunk_bytes", 1, 10**9)
    n_resamples = _req_exact_int(n_resamples, "n_resamples", 100, 100000)
    if seeds is None:
        use_seeds = POWER_SWEEP_SEEDS
    else:
        if type(seeds) not in (list, tuple):
            raise ValueError(f"seeds must be list/tuple or None, got {type(seeds).__name__}")
        if not (1 <= len(seeds) <= 500):
            raise ValueError(f"seeds length must be in 1..500, got {len(seeds)}")
        use_seeds = tuple(seeds)
    for i, s in enumerate(use_seeds):
        if type(s) is not str or not (1 <= len(s) <= 256) or s != s.strip():
            raise ValueError(f"seeds[{i}] must be a non-empty trimmed str of len <= 256")
    if len(set(use_seeds)) != len(use_seeds):
        raise ValueError("seeds must be unique")
    if seeds is None:
        if not (
            set(TRAIN_SEEDS).isdisjoint(HELDOUT_SEEDS)
            and set(TRAIN_SEEDS).isdisjoint(POWER_SWEEP_SEEDS)
            and set(HELDOUT_SEEDS).isdisjoint(POWER_SWEEP_SEEDS)
        ):
            raise ValueError("3-way seed splits must be pairwise strictly disjoint")

    families = [
        ("100node_5cone", build_100node_multicone_dag),
        ("200node_8cone", build_200node_8cone_dag),
        ("500node_12cone", build_500node_12cone_dag),
        ("1000node_16cone", build_1000node_16cone_dag),
    ]

    per_family_metrics: Dict[str, List[Dict[str, Dict[str, int]]]] = {f: [] for f, _ in families}
    canonical_metrics: Dict[str, Dict[str, Dict[str, int]]] = {}
    for fam_name, builder in families:
        base_deps, base_sizes = builder()
        canonical_metrics[fam_name] = {
            p: _eval_variant(base_deps, base_sizes, _run_policy(p, base_deps, base_sizes, max_chunk_bytes))
            for p in ALL_POLICIES
        }
        for s in use_seeds:
            sd, ss = relabel_dag_shuffled_names(base_deps, base_sizes, s)
            rec = {
                p: _eval_variant(sd, ss, _run_policy(p, sd, ss, max_chunk_bytes))
                for p in ALL_POLICIES
            }
            per_family_metrics[fam_name].append(rec)

    n_seeds = len(use_seeds)
    n_total = n_seeds * len(families)
    per_scale_summary: Dict[str, Dict[str, Any]] = {}
    per_scale_hi_total: Dict[Tuple[str, str], int] = {}
    overall_vs_lazy: Dict[str, Any] = {}
    prereg_gate: Dict[str, Any] = {}

    scale_chunk_threshold = (48 * n_seeds + 49) // 50  # 48/50 for n=50
    overall_chunk_threshold = (190 * n_total + 199) // 200  # 190/200 for n=200

    for fam_name, _ in families:
        rows = per_family_metrics[fam_name]
        fstat: Dict[str, Any] = {}
        for p in ALL_POLICIES:
            peaks = [r[p]["peak_resident_bytes"] for r in rows]
            chunks = [r[p]["chunks"] for r in rows]
            cross = [r[p]["cross_chunk_node_edges"] for r in rows]
            sp = sorted(peaks)
            entry: Dict[str, Any] = {
                "sum_peak": sum(peaks),
                "mean_peak": round(sum(peaks) / n_seeds, 1),
                "min_peak": sp[0],
                "median_peak": _quantile_linear(sp, 1, 2),
                "p90_peak": _quantile_linear(sp, 9, 10),
                "max_peak": sp[-1],
                "mean_chunks": round(sum(chunks) / n_seeds, 2),
                "mean_cross": round(sum(cross) / n_seeds, 2),
            }
            if p != "lazy":
                peak_diffs = [r[p]["peak_resident_bytes"] - r["lazy"]["peak_resident_bytes"] for r in rows]
                wins = sum(1 for d in peak_diffs if d < 0)
                ties = sum(1 for d in peak_diffs if d == 0)
                losses = sum(1 for d in peak_diffs if d > 0)
                ch_le = sum(1 for r in rows if r[p]["chunks"] <= r["lazy"]["chunks"])
                ch_lt = sum(1 for r in rows if r[p]["chunks"] < r["lazy"]["chunks"])
                seed_offset = int(hashlib.sha256(f"{fam_name}:{p}".encode("utf-8")).hexdigest()[:8], 16)
                boot, hi_total = _paired_bootstrap_ci95_exact(peak_diffs, n_resamples=n_resamples, seed=20261224 + (seed_offset % 100000))
                per_scale_hi_total[(fam_name, p)] = hi_total
                entry["vs_lazy"] = {
                    "wins": wins,
                    "ties": ties,
                    "losses": losses,
                    "chunks_le_lazy": ch_le,
                    "chunks_lt_lazy": ch_lt,
                    "peak_diff_bootstrap": boot,
                }
            fstat[p] = entry
        per_scale_summary[fam_name] = fstat

    for p in ALL_POLICIES:
        if p == "lazy":
            continue
        all_diffs: List[int] = []
        wins = ties = losses = ch_le = ch_lt = both_win = 0
        for fam_name, _ in families:
            for r in per_family_metrics[fam_name]:
                dp = r[p]["peak_resident_bytes"] - r["lazy"]["peak_resident_bytes"]
                all_diffs.append(dp)
                if dp < 0:
                    wins += 1
                elif dp == 0:
                    ties += 1
                else:
                    losses += 1
                if r[p]["chunks"] <= r["lazy"]["chunks"]:
                    ch_le += 1
                if r[p]["chunks"] < r["lazy"]["chunks"]:
                    ch_lt += 1
                if dp < 0 and r[p]["chunks"] < r["lazy"]["chunks"]:
                    both_win += 1
        seed_offset = int(hashlib.sha256(f"overall:{p}".encode("utf-8")).hexdigest()[:8], 16)
        boot_all, hi_total_all = _paired_bootstrap_ci95_exact(all_diffs, n_resamples=n_resamples, seed=20261224 + (seed_offset % 100000))
        overall_vs_lazy[p] = {
            "total_configs": n_total,
            "wins": wins,
            "ties": ties,
            "losses": losses,
            "chunks_le_lazy": ch_le,
            "chunks_lt_lazy": ch_lt,
            "strictly_beats_peak_and_chunks": both_win,
            "peak_diff_bootstrap": boot_all,
        }
        scale_ci_neg = {
            fam: per_scale_hi_total[(fam, p)] < 0
            for fam, _ in families
        }
        scale_ch_ok = {
            fam: per_scale_summary[fam][p]["vs_lazy"]["chunks_le_lazy"] >= scale_chunk_threshold
            for fam, _ in families
        }
        prereg_gate[p] = {
            "overall_ci95_upper_lt_0": hi_total_all < 0,
            "overall_chunks_le_ok": ch_le >= overall_chunk_threshold,
            "per_scale_ci95_upper_lt_0": scale_ci_neg,
            "per_scale_chunks_le_ok": scale_ch_ok,
            "passes_prereg_gate": (
                hi_total_all < 0
                and ch_le >= overall_chunk_threshold
                and all(scale_ci_neg.values())
                and all(scale_ch_ok.values())
            ),
        }

    result: Dict[str, Any] = {
        "schema": "das.phase20_power_sweep_dynamic_consumer.v1",
        "cycle": 11,
        "phase": 20,
        "points_weight": 0.0,
        "hash_convention": HASH_CONVENTION,
        "max_chunk_bytes": max_chunk_bytes,
        "n_seeds": n_seeds,
        "n_shuffled_configs_per_policy": n_total,
        "seeds": list(use_seeds),
        "three_way_splits_disjoint": (
            set(TRAIN_SEEDS).isdisjoint(HELDOUT_SEEDS)
            and set(TRAIN_SEEDS).isdisjoint(use_seeds)
            and set(HELDOUT_SEEDS).isdisjoint(use_seeds)
        ),
        "prereg_thresholds": {
            "ci95_peak_upper": "< 0",
            "per_scale_chunks_le_lazy_min": f"{scale_chunk_threshold}/{n_seeds}",
            "overall_chunks_le_lazy_min": f"{overall_chunk_threshold}/{n_total}",
            "bootstrap_resamples": n_resamples,
        },
        "policies": list(ALL_POLICIES),
        "canonical_metrics": canonical_metrics,
        "per_scale_summary": per_scale_summary,
        "overall_vs_lazy": overall_vs_lazy,
        "prereg_gate": prereg_gate,
    }
    payload = json.dumps(result, sort_keys=True).encode("utf-8")
    result["receipt_sha256"] = hashlib.sha256(payload).hexdigest()
    return result


if __name__ == "__main__":
    out = run_phase20_power_sweep(12000)
    print(json.dumps(out, indent=2, sort_keys=True))
