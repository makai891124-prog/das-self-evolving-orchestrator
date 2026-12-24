"""Phase 19 / Cycle 10: Adaptive Per-Scale `(θ, Δ)` Cone Scheduler & Held-Out Evaluation.

Tests whether a **deterministic, integer-only, scale-aware selector** fitted ONLY on
`phase18_s01..s10` generalizes to strictly held-out seeds `phase19_s11..s20` across
`100n / 200n / 500n / 1000n` DAGs at `cap = 12000` (40 shuffled + 4 canonical = 44 configs).

Three pre-registered rule tables (zero learned weights, zero tuning on `phase19_s11..s20`):
- `sel_mono_theta`: `N <= 150 -> (1, 1, None)`, `N > 150 -> (1, 10, None)` (weakly decreasing θ).
- `sel_mono_joint`: `N <= 150 -> (1, 1, None)`, `150 < N <= 350 -> (1, 1, 2)`, `N > 350 -> (1, 4, 0)`
  (weakly decreasing θ AND Δ, treating `None` as +∞).
- `sel_fitted_4tier`: `N <= 150 -> (1, 1, None)`, `150 < N <= 350 -> (1, 1, 2)`,
  `350 < N <= 750 -> (1, 4, 0)`, `N > 750 -> (3, 20, None)` (weakly decreasing θ, empirical Δ).

`points_weight == 0.0` strictly preserved.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, Dict, List, Mapping, Sequence, Tuple

from orchestrator.adaptive_flush_cone_scheduler import _req_exact_int
from orchestrator.cone_aware_streaming_scheduler import (
    _compute_cone_ids,
    build_200node_8cone_dag,
)
from orchestrator.lazy_noflush_cone_scheduler import lazy_noflush_cone_skyline_pack
from orchestrator.lazy_root_cone_scheduler import (
    _validate_inputs,
    build_500node_12cone_dag,
    lazy_root_cone_skyline_pack,
)
from orchestrator.lifetime_pinning_cone_scheduler import lifetime_pinning_cone_skyline_pack
from orchestrator.packed_root_cone_scheduler import (
    build_1000node_16cone_dag,
    packed_root_cone_skyline_pack,
    relabel_dag_shuffled_names,
)
from orchestrator.streaming_wavefront_executor import (
    build_100node_multicone_dag,
    simulate_streaming_wavefront_liveness,
)

TRAIN_SEEDS: Tuple[str, ...] = tuple(f"phase18_s{i:02d}" for i in range(1, 11))
HELDOUT_SEEDS: Tuple[str, ...] = tuple(f"phase19_s{i:02d}" for i in range(11, 21))

RULE_TABLES: Tuple[str, ...] = ("sel_mono_theta", "sel_mono_joint", "sel_fitted_4tier")


def extract_dag_scale_features(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
) -> Dict[str, int]:
    """Extract deterministic integer-only DAG scale features (no float64).

    Delegates input validation (acyclicity, exact-int node sizes, max_chunk_bytes)
    and edge dedup/normalization to `_validate_inputs` from
    `orchestrator.lazy_root_cone_scheduler` (which delegates DAG checks to
    `wavefront_skyline_scheduler._validate_dag`). Note: `adaptive_scale_cone_skyline_pack`
    performs a metadata-only feature extraction pass before calling the base packer,
    keeping `plan["method"]` as the base packer's parameter tag while recording
    `plan["rule_name"]` separately.
    """
    max_chunk_bytes = _req_exact_int(max_chunk_bytes, "max_chunk_bytes", 1, 10**9)
    nodes, dep_map, rdeps_set, node_size = _validate_inputs(deps, sizes, max_chunk_bytes)
    if not nodes:
        return {
            "node_count": 0,
            "cone_count": 0,
            "max_height": 0,
            "total_bytes": 0,
            "bytes_per_cap_floor": 0,
        }
    cone_of = _compute_cone_ids(nodes, dep_map)
    cone_count = len(set(cone_of.values()))
    height_memo: Dict[str, int] = {}
    outdeg = {u: len(rdeps_set[u]) for u in nodes}
    stack = [u for u in nodes if outdeg[u] == 0]
    while stack:
        u = stack.pop()
        if not rdeps_set[u]:
            height_memo[u] = 0
        else:
            best_h = 0
            for nxt in rdeps_set[u]:
                if height_memo[nxt] > best_h:
                    best_h = height_memo[nxt]
            height_memo[u] = 1 + best_h
        for p in dep_map[u]:
            outdeg[p] -= 1
            if outdeg[p] == 0:
                stack.append(p)
    total_bytes = sum(node_size[u] for u in nodes)
    return {
        "node_count": len(nodes),
        "cone_count": cone_count,
        "max_height": max(height_memo.values()),
        "total_bytes": total_bytes,
        "bytes_per_cap_floor": total_bytes // max_chunk_bytes,
    }


def select_scale_params(rule_name: str, node_count: int) -> Tuple[int, int, int | None]:
    """Return `(flush_num, flush_den, pin_max_gap)` for a pre-registered integer rule table."""
    if type(rule_name) is not str:
        raise ValueError(f"rule_name must be exact str, got {type(rule_name).__name__}")
    node_count = _req_exact_int(node_count, "node_count", 0, 10**9)
    if rule_name == "sel_mono_theta":
        if node_count <= 150:
            return (1, 1, None)
        return (1, 10, None)
    if rule_name == "sel_mono_joint":
        if node_count <= 150:
            return (1, 1, None)
        if node_count <= 350:
            return (1, 1, 2)
        return (1, 4, 0)
    if rule_name == "sel_fitted_4tier":
        if node_count <= 150:
            return (1, 1, None)
        if node_count <= 350:
            return (1, 1, 2)
        if node_count <= 750:
            return (1, 4, 0)
        return (3, 20, None)
    raise ValueError(f"unknown rule_name: {rule_name!r}; expected one of {RULE_TABLES}")


def adaptive_scale_cone_skyline_pack(
    deps: Mapping[str, List[str]],
    sizes: Mapping[str, int],
    max_chunk_bytes: int = 12000,
    rule_name: str = "sel_fitted_4tier",
    cone_first: bool = True,
    tie_seed: str | None = None,
) -> Dict[str, Any]:
    """Select `(flush_num, flush_den, pin_max_gap)` from `node_count` and pack lazily."""
    feats = extract_dag_scale_features(deps, sizes, max_chunk_bytes)
    fn, fd, gap = select_scale_params(rule_name, feats["node_count"])
    plan = lifetime_pinning_cone_skyline_pack(
        deps,
        sizes,
        max_chunk_bytes=max_chunk_bytes,
        flush_num=fn,
        flush_den=fd,
        pin_max_gap=gap,
        cone_first=cone_first,
        tie_seed=tie_seed,
    )
    plan["rule_name"] = rule_name
    plan["scale_features"] = feats
    plan["selected_params"] = {"flush_num": fn, "flush_den": fd, "pin_max_gap": gap}
    return plan


def _eval_variant(deps: Mapping[str, List[str]], sizes: Mapping[str, int], plan: Mapping[str, Any]) -> Dict[str, int]:
    sim = simulate_streaming_wavefront_liveness(deps, sizes, plan)
    return {
        "peak_resident_bytes": int(sim["peak_resident_bytes"]),
        "chunks": len(plan["chunks"]),
        "cross_chunk_node_edges": int(plan["cross_chunk_node_edges"]),
    }


def _evaluate_seed_split(
    split_name: str,
    seeds: Sequence[str],
    max_chunk_bytes: int,
    include_configs: bool = False,
) -> Dict[str, Any]:
    families = [
        ("100node_5cone", build_100node_multicone_dag),
        ("200node_8cone", build_200node_8cone_dag),
        ("500node_12cone", build_500node_12cone_dag),
        ("1000node_16cone", build_1000node_16cone_dag),
    ]
    baseline_specs: List[Tuple[str, int, int, int | None]] = [
        ("theta_1_10", 1, 10, None),
        ("theta_3_20", 3, 20, None),
        ("pin_1_4_gap0", 1, 4, 0),
        ("pin_1_4_gap5", 1, 4, 5),
        ("pin_1_1_gap2", 1, 1, 2),
    ]
    all_methods = ["lazy", "packed", "lazy_noflush"] + [b[0] for b in baseline_specs] + list(RULE_TABLES)

    configs: List[Dict[str, Any]] = []
    for fam_name, builder in families:
        base_deps, base_sizes = builder()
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
            for bname, fn, fd, gap in baseline_specs:
                bp = lifetime_pinning_cone_skyline_pack(
                    deps, sizes, max_chunk_bytes, flush_num=fn, flush_den=fd, pin_max_gap=gap, cone_first=True
                )
                metrics[bname] = _eval_variant(deps, sizes, bp)
            for rname in RULE_TABLES:
                rp = adaptive_scale_cone_skyline_pack(
                    deps, sizes, max_chunk_bytes=max_chunk_bytes, rule_name=rname, cone_first=True
                )
                metrics[rname] = _eval_variant(deps, sizes, rp)
            configs.append({"family": fam_name, "mode": mode, "seed": seed, "metrics": metrics})

    shuffled_family_stats: Dict[str, Dict[str, Any]] = {}
    exact_sums: Dict[Tuple[str, str], Tuple[int, int, int]] = {}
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
    for m in all_methods:
        if m == "lazy":
            continue
        wins = ties = losses = chunks_le = chunks_lt = both_win = 0
        for c in shuffled_40:
            mp = c["metrics"][m]["peak_resident_bytes"]
            lp = c["metrics"]["lazy"]["peak_resident_bytes"]
            mc = c["metrics"][m]["chunks"]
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
        vs_lazy_40[m] = {
            "peak_wins_of_40": wins,
            "peak_ties_of_40": ties,
            "peak_losses_of_40": losses,
            "chunks_le_lazy_of_40": chunks_le,
            "chunks_lt_lazy_of_40": chunks_lt,
            "strictly_beats_lazy_peak_and_chunks_of_40": both_win,
        }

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

    selector_gate: Dict[str, Dict[str, Any]] = {}
    for rname in RULE_TABLES:
        scale_le = {}
        for fam_name, _ in families:
            rp_sum, rc_sum, _n = exact_sums[(fam_name, rname)]
            lp_sum, lc_sum, _ln = exact_sums[(fam_name, "lazy")]
            scale_le[fam_name] = {
                "mean_peak_le_lazy": rp_sum <= lp_sum,
                "mean_peak_delta_bytes": round((rp_sum - lp_sum) / len(seeds), 1),
                "mean_chunks_le_lazy": rc_sum <= lc_sum,
                "mean_chunks_delta": round((rc_sum - lc_sum) / len(seeds), 2),
            }
        selector_gate[rname] = {
            "all_4_scales_mean_peak_le_lazy": all(v["mean_peak_le_lazy"] for v in scale_le.values()),
            "chunks_le_lazy_40_of_40": vs_lazy_40[rname]["chunks_le_lazy_of_40"] == len(shuffled_40),
            "passes_joint_success_criterion": (
                all(v["mean_peak_le_lazy"] for v in scale_le.values())
                and vs_lazy_40[rname]["chunks_le_lazy_of_40"] == len(shuffled_40)
            ),
            "per_scale": scale_le,
        }

    out: Dict[str, Any] = {
        "split": split_name,
        "seeds": list(seeds),
        "config_count": len(configs),
        "shuffled_config_count": len(shuffled_40),
        "shuffled_family_stats": shuffled_family_stats,
        "vs_lazy_shuffled_40": vs_lazy_40,
        "pareto_frontier_shuffled": pareto,
        "selector_gate": selector_gate,
    }
    if include_configs:
        out["configs"] = configs
    return out


def run_phase19_adaptive_scale_heldout_sweep(max_chunk_bytes: int = 12000) -> Dict[str, Any]:
    """Run held-out `phase19_s11..s20` evaluation alongside `phase18_s01..s10` train summary."""
    max_chunk_bytes = _req_exact_int(max_chunk_bytes, "max_chunk_bytes", 1, 10**9)
    if not set(TRAIN_SEEDS).isdisjoint(HELDOUT_SEEDS):
        raise ValueError("train and held-out seed splits must be strictly disjoint")

    heldout = _evaluate_seed_split("heldout_phase19_s11_to_s20", HELDOUT_SEEDS, max_chunk_bytes, include_configs=True)
    train = _evaluate_seed_split("train_phase18_s01_to_s10", TRAIN_SEEDS, max_chunk_bytes, include_configs=False)

    result: Dict[str, Any] = {
        "schema": "das.phase19_adaptive_scale_heldout_sweep.v1",
        "cycle": 10,
        "phase": 19,
        "points_weight": 0.0,
        "hash_convention": "sha256(json.dumps(payload_without_receipt_sha256, sort_keys=True))",
        "max_chunk_bytes": max_chunk_bytes,
        "train_seeds_disjoint_from_heldout": True,
        "rule_tables": {
            "sel_mono_theta": "N<=150:(1,1,None); N>150:(1,10,None)",
            "sel_mono_joint": "N<=150:(1,1,None); 150<N<=350:(1,1,2); N>350:(1,4,0)",
            "sel_fitted_4tier": "N<=150:(1,1,None); 150<N<=350:(1,1,2); 350<N<=750:(1,4,0); N>750:(3,20,None)",
        },
        "train_summary": train,
        "heldout_evaluation": heldout,
    }
    payload = json.dumps(result, sort_keys=True).encode("utf-8")
    result["receipt_sha256"] = hashlib.sha256(payload).hexdigest()
    return result


if __name__ == "__main__":
    out = run_phase19_adaptive_scale_heldout_sweep(12000)
    summary = dict(out)
    summary["heldout_evaluation"] = {k: v for k, v in out["heldout_evaluation"].items() if k != "configs"}
    print(json.dumps(summary, indent=2, sort_keys=True))
