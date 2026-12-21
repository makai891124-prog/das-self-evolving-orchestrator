"""Phase 10 / Cycle 1: CEV v2 Dual-Envelope Peak-Skyline & Potential-Connection Capturer.

Upgrades `capability_problem_capturer.py` (CEV v1, kept intact for backward compatibility)
with the mathematically formalized operators from `das-mathpy-universal-toolkit` `M28`:

  1. Strict Zero-Points-Weight Invariant (`points_weight == 0.0` locked and verified);
  2. Non-Local Peak-Launch Skyline Gain (`skyline_gain`): treats verified `PROVED` peaks in
     `ProblemContourLedger` as vantage points in 7D structural space (`STRUCTURAL_AXES`),
     maximizing `vantage = 0.50 * cos(theta) + 0.50 * sin(theta)` (uniquely maximized at
     `theta = 45°`, `sim ≈ 0.7071`, chordal dist `≈ 0.7654` on `S^6_+`; note: no occlusion
     filter or mass weighting is applied inside `vantage` itself);
  3. Smooth 7D Metadynamics Wall-Repulsion Field (`smooth_wall_penalty`): applies a
     Michaelis-Menten-capped Gaussian sum `wall_kernel_weight * x / (1 + x)` over ALL
     unbreakable `OBSTRUCTED_GAP` clusters in `ProblemContourLedger`.
     HONEST NOTE: Because `x / (1 + x) < 1`, static smooth penalties remain strictly bounded
     (`< wall_kernel_weight` and `< saturation_kernel_weight`), unlike the unbounded linear
     barrier `k * lam` of Lean `M28` Theorem 12;
  4. Local Summit Saturation Deflation (`smooth_sat_penalty`): smooth local deflation around
     already-climbed `PROVED` peaks so the agent launches outward;
  5. Mass-Weighted Structural Gravitational Barycenter & Transfer Connection (`connection_potential`):
     uses cross-domain active-axis breadth as mass (strictly zero leaderboard points), excludes
     self/canonical-alias matches and unbreakable `OBSTRUCTED_GAP` wall cards from positive
     transfer credits.

Zero hardcoded local user paths; deterministic SHA-256 receipts.
"""

from __future__ import annotations

import hashlib
import json
import math
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence

from orchestrator.capability_problem_capturer import (
    build_dual_domain_candidate_pool,
    capture_and_rank_problems,
)
from orchestrator.gap_contour_transfer_engine import load_contour_ledger
from orchestrator.portfolio_registry import resolve_portfolio_root


def _ensure_toolkit_importable() -> None:
    port = resolve_portfolio_root()
    tk_root = port / "das-mathpy-universal-toolkit"
    if tk_root.is_dir() and str(tk_root) not in sys.path:
        sys.path.insert(0, str(tk_root))


_ensure_toolkit_importable()

from das_math_toolkit.structural_morphism_mapper import (  # noqa: E402
    STRUCTURAL_AXES,
    detect_cross_domain_transfers,
    map_problem_to_core_modules,
)

UNBREAKABLE_WALL_CLASSES = frozenset(
    {
        "LOGIC_ZFC_WALL",
        "CI_CLOSURE_LIMIT",
        "OPEN_FRONTIER_EQUIVALENCE",
        "NUMERICAL_LOWER_BOUND_WALL",
    }
)

_CANONICAL_ALIASES: Dict[str, str] = {
    "physlib-issue-1893-poisson-bracket-jacobi": "PHYS-P9-01",
    "physlib-issue-438-pati-salam-gauge-anomaly": "PHYS-P9-02",
    "axqm-pauli-clifford-stabilizer-symplectic": "PHYS-P9-03",
    "physlib-fibonacci-quasicrystal": "PHYS-P9-04",
}


@dataclass(frozen=True)
class CEVv2Config:
    """Configuration for Dual-Envelope Peak-Skyline + Potential-Connection CEV v2."""

    skyline_weight: float = 0.30
    connection_weight: float = 0.24
    info_gain_weight: float = 0.20
    model_gap_weight: float = 0.14
    oracle_bw_weight: float = 0.12
    # Potential-field shaping parameters (calibrated to chordal distances on S^6_+)
    wall_kernel_weight: float = 0.52
    wall_kernel_sigma: float = 0.30
    exact_wall_penalty: float = 0.78
    saturation_kernel_weight: float = 0.45
    saturation_kernel_sigma: float = 0.28
    exact_proved_penalty: float = 0.85
    # Ablation switches
    use_saturation: bool = True
    use_wall_repulsion: bool = True
    use_smooth_wall_kernel: bool = True
    use_smooth_sat_kernel: bool = True
    use_skyline_launch: bool = True
    use_connection_field: bool = True
    # Hard epistemic lock
    points_weight: float = 0.0

    def __post_init__(self) -> None:
        allowed_types: List[type] = [int, float]
        np_mod = sys.modules.get("numpy")
        if np_mod is not None:
            for tname in ("float16", "float32", "float64", "int32", "int64"):
                t_obj = getattr(np_mod, tname, None)
                if isinstance(t_obj, type):
                    allowed_types.append(t_obj)
        allowed_tuple = tuple(allowed_types)

        def _checked_finite_real(val: Any, name: str) -> float:
            # Strict exact type identity prevents duck-typed __module__/__name__ spoofing, bool/np.bool_, and subclasses.
            if type(val) not in allowed_tuple:
                raise ValueError(
                    f"CEVv2Config.{name} must be an exact int/float/numpy real scalar (bool/subclasses rejected), got {val!r}."
                )
            try:
                fv = float(val)
            except OverflowError as exc:
                raise ValueError(f"CEVv2Config.{name} overflowed float64.") from exc
            if not math.isfinite(fv):
                raise ValueError(f"CEVv2Config.{name} must be finite, got {val!r}.")
            return fv

        pw = _checked_finite_real(self.points_weight, "points_weight")
        if pw != 0.0:
            raise ValueError("CEVv2Config.points_weight MUST remain strictly 0.0.")
        object.__setattr__(self, "points_weight", 0.0)

        pos_names = (
            "skyline_weight",
            "connection_weight",
            "info_gain_weight",
            "model_gap_weight",
            "oracle_bw_weight",
        )
        pos_weights: List[float] = []
        for name in pos_names:
            w = _checked_finite_real(getattr(self, name), name)
            if w < 0.0:
                raise ValueError("CEV v2 positive axis weights must be finite and non-negative.")
            object.__setattr__(self, name, w)
            pos_weights.append(w)
        if abs(sum(pos_weights) - 1.0) > 1e-6:
            raise ValueError(f"CEV v2 positive axis weights must sum to 1.0, got {sum(pos_weights)}")
        for name in (
            "wall_kernel_weight",
            "exact_wall_penalty",
            "saturation_kernel_weight",
            "exact_proved_penalty",
        ):
            kw = _checked_finite_real(getattr(self, name), name)
            if kw < 0.0:
                raise ValueError("Penalty weights must be finite and non-negative.")
            object.__setattr__(self, name, kw)
        for name in ("wall_kernel_sigma", "saturation_kernel_sigma"):
            sig = _checked_finite_real(getattr(self, name), name)
            if sig <= 0.0:
                raise ValueError("Kernel bandwidths sigma must be finite and strictly positive.")
            object.__setattr__(self, name, sig)


DEFAULT_CEV_V2_CONFIG = CEVv2Config()


def _parse_valid_sig_vec(raw: Any, expected_dim: int = len(STRUCTURAL_AXES)) -> Optional[List[float]]:
    """Return unit-normalized finite vector or `None` if malformed, non-finite, or zero."""
    if not isinstance(raw, (list, tuple)) or len(raw) != expected_dim:
        return None
    vals: List[float] = []
    for item in raw:
        if isinstance(item, bool) or not isinstance(item, (int, float)):
            return None
        fv = float(item)
        if not math.isfinite(fv):
            return None
        vals.append(fv)
    norm = math.hypot(*vals)
    if (not math.isfinite(norm)) or norm <= 0.0:
        return None
    return [v / norm for v in vals]


def _unit_vec(vec: Sequence[float]) -> List[float]:
    parsed = _parse_valid_sig_vec(list(vec), expected_dim=len(vec) if vec else len(STRUCTURAL_AXES))
    if parsed is None:
        raise ValueError("Signature vector must contain finite numeric entries with positive norm.")
    return parsed


def _cosine(a: Sequence[float], b: Sequence[float]) -> float:
    if len(a) != len(b) or len(a) == 0:
        raise ValueError("Vectors must have equal non-zero length for cosine similarity")
    fa = [float(x) for x in a]
    fb = [float(y) for y in b]
    if any(not math.isfinite(v) for v in fa) or any(not math.isfinite(v) for v in fb):
        return 0.0
    na = math.hypot(*fa)
    nb = math.hypot(*fb)
    if (not math.isfinite(na)) or (not math.isfinite(nb)) or na <= 0.0 or nb <= 0.0:
        return 0.0
    raw = sum((x / na) * (y / nb) for x, y in zip(fa, fb))
    if not math.isfinite(raw):
        return 0.0
    return max(-1.0, min(1.0, raw))


def _angular_dist(a: Sequence[float], b: Sequence[float]) -> float:
    """Chordal distance on the unit 7D structural sphere in [0, 2]."""
    if len(a) != len(b):
        raise ValueError("Vectors must have equal length for angular distance")
    ua = _unit_vec(a)
    ub = _unit_vec(b)
    return math.hypot(*(x - y for x, y in zip(ua, ub)))


def _safe_float(val: Any, default: float = 0.0) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        return default
    fv = float(val)
    return fv if math.isfinite(fv) else default


def _alias_family(pid: str) -> set[str]:
    fam = {pid}
    alias_pid = _CANONICAL_ALIASES.get(pid)
    if alias_pid:
        fam.add(alias_pid)
    for src_a, dst_a in _CANONICAL_ALIASES.items():
        if dst_a == pid or (alias_pid and dst_a == alias_pid):
            fam.add(src_a)
            fam.add(dst_a)
    return fam


def compute_peak_field_state(ledger_cards: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    """Build the accumulated Peak-Mass Barycenter & Barrier Field from `ProblemContourLedger`."""
    proved_peaks: List[Dict[str, Any]] = []
    wall_barriers: List[Dict[str, Any]] = []
    partial_ridges: List[Dict[str, Any]] = []
    skipped_invalid = 0

    for card in ledger_cards:
        uvec = _parse_valid_sig_vec(card.get("signature_vector"))
        if uvec is None:
            skipped_invalid += 1
            continue
        out = str(card.get("outcome", "")).upper()
        obs = str(card.get("obstruction_class", "")).upper()
        pid = str(card.get("problem_id", "unknown"))

        if out == "PROVED":
            raw_axes = card.get("active_axes")
            if raw_axes is None:
                active_axes: set[str] = set()
            elif isinstance(raw_axes, (list, tuple, set, frozenset)):
                active_axes = {str(ax) for ax in raw_axes if isinstance(ax, str) and ax}
            else:
                raise ValueError(f"active_axes must be a collection of axis names for {pid}, got {raw_axes!r}")
            mass = max(1.0, 1.0 + 0.5 * len(active_axes))
            proved_peaks.append(
                {
                    "problem_id": pid,
                    "domain": str(card.get("domain", "math")).lower(),
                    "vector": uvec,
                    "mass": round(mass, 6),
                }
            )
        elif out == "OBSTRUCTED_GAP" and obs in UNBREAKABLE_WALL_CLASSES:
            wall_barriers.append(
                {
                    "problem_id": pid,
                    "obstruction_class": obs,
                    "vector": uvec,
                    "severity": 1.0 if obs in {"LOGIC_ZFC_WALL", "OPEN_FRONTIER_EQUIVALENCE"} else 0.85,
                }
            )
        elif out == "PARTIAL_CONTOUR":
            partial_ridges.append(
                {
                    "problem_id": pid,
                    "vector": uvec,
                    "gap_magnitude": max(0.0, _safe_float(card.get("gap_magnitude"), 0.0)),
                }
            )

    total_mass = sum(p["mass"] for p in proved_peaks)
    if total_mass > 0.0:
        bary = [
            sum(p["mass"] * p["vector"][d] for p in proved_peaks) / total_mass
            for d in range(len(STRUCTURAL_AXES))
        ]
        confined = all(
            min(p["vector"][d] for p in proved_peaks) - 1e-12
            <= bary[d]
            <= max(p["vector"][d] for p in proved_peaks) + 1e-12
            for d in range(len(STRUCTURAL_AXES))
        )
    else:
        bary = [1.0 / math.sqrt(len(STRUCTURAL_AXES)) for _ in STRUCTURAL_AXES]
        confined = True

    return {
        "proved_peak_count": len(proved_peaks),
        "wall_barrier_count": len(wall_barriers),
        "partial_ridge_count": len(partial_ridges),
        "skipped_invalid_cards": skipped_invalid,
        "total_peak_mass": round(total_mass, 6),
        "barycenter_7d": [round(v, 6) for v in bary],
        "barycenter_confined": confined,
        "proved_peaks": proved_peaks,
        "wall_barriers": wall_barriers,
        "partial_ridges": partial_ridges,
    }


def _candidate_signature_vector(candidate: Mapping[str, Any]) -> Tuple[Dict[str, Any], List[float]]:
    pid = str(candidate.get("problem_id") or candidate.get("id") or "unknown")
    desk = str(candidate.get("desk") or candidate.get("problem") or "unknown").lower()
    title = str(candidate.get("title") or pid)
    description = str(candidate.get("description") or candidate.get("summary") or title)
    tags = list(candidate.get("tags") or ())
    lean_stmt = str(candidate.get("lean_statement") or "")
    mapped = map_problem_to_core_modules(
        problem_id=pid,
        description=f"{title} {description} {desk}",
        tags=tags,
        lean_statement=lean_stmt,
        top_k=5,
    )
    return mapped, _unit_vec(mapped["signature"]["vector"])


def score_problem_cev_v2(
    candidate: Mapping[str, Any],
    ledger_cards: Sequence[Mapping[str, Any]] = (),
    field_state: Optional[Mapping[str, Any]] = None,
    config: CEVv2Config = DEFAULT_CEV_V2_CONFIG,
) -> Dict[str, Any]:
    """Score one candidate with CEV v2 Dual-Envelope Peak-Skyline + Potential-Connection.

    `candidate.get("points")` and `candidate.get("score_hint")` are NEVER read.
    """
    state = field_state if field_state is not None else compute_peak_field_state(ledger_cards)

    pid = str(candidate.get("problem_id") or candidate.get("id") or "unknown")
    domain = str(candidate.get("domain") or "math").lower()
    desk = str(candidate.get("desk") or candidate.get("problem") or "unknown").lower()
    title = str(candidate.get("title") or pid)
    description = str(candidate.get("description") or candidate.get("summary") or title)
    closure_raw = candidate.get("closure_modules")
    closure_modules: Optional[int] = None
    if closure_raw is not None:
        if isinstance(closure_raw, bool) or not isinstance(closure_raw, int):
            raise ValueError(f"closure_modules must be a strict non-negative int for {pid}: {closure_raw!r}")
        if closure_raw < 0:
            raise ValueError(f"closure_modules must be finite and non-negative for {pid}: {closure_raw!r}")
        closure_modules = closure_raw
    oracle_kind = str(
        candidate.get("oracle_kind") or ("physlib_lean4" if domain == "physics" else "goldbach_lean4")
    ).lower()
    active_claims = max(0, int(_safe_float(candidate.get("active_claims"), 0.0)))

    mapped, sig_vec = _candidate_signature_vector(candidate)
    active_axes = mapped["signature"]["active_axes"]
    flagship_res = mapped["flagship_resonance"]
    max_flagship = max(flagship_res.values()) if flagship_res else 0.0
    gap_mag = float(mapped["gap_magnitude"])

    # 1. Dual-Envelope Skyline Launch Gain
    # On S^6_+, vantage = 0.50*cos(theta) + 0.50*sin(theta) peaks uniquely at theta = 45 deg
    # (cos = sin = sqrt(2)/2 ≈ 0.7071, chordal dist ≈ 0.7654).
    proved_peaks = state["proved_peaks"]
    if config.use_skyline_launch and proved_peaks:
        launch_scores = []
        nearest_peak_dist = 2.0
        best_launch_pid = "none"
        for pk in proved_peaks:
            dist = _angular_dist(sig_vec, pk["vector"])
            sim = _cosine(sig_vec, pk["vector"])
            if dist < nearest_peak_dist:
                nearest_peak_dist = dist
            orth_stretch = math.sqrt(max(0.0, 1.0 - sim * sim))
            vantage = 0.50 * sim + 0.50 * orth_stretch
            launch_scores.append((vantage, pk["problem_id"]))
        best_vantage, best_launch_pid = max(launch_scores, key=lambda x: x[0])
        skyline_gain = min(1.0, 0.45 * best_vantage + 0.35 * max_flagship + 0.20 * min(1.0, gap_mag / 0.45))
    else:
        nearest_peak_dist = 2.0
        best_launch_pid = "none"
        skyline_gain = min(1.0, 0.72 * max_flagship + 0.28 * min(1.0, gap_mag / 0.45))

    # 2. Parallel-Transport Connection & Barycenter Pull
    # Exclude self + full bidirectional (forward & reverse) canonical alias family AND unbreakable walls!
    alias_family = _alias_family(pid)
    excluded_ids = alias_family
    transfer_pool = [
        c
        for c in ledger_cards
        if str(c.get("problem_id", "")) not in excluded_ids
        and _parse_valid_sig_vec(c.get("signature_vector")) is not None
        and not (
            str(c.get("outcome", "")).upper() == "OBSTRUCTED_GAP"
            and str(c.get("obstruction_class", "")).upper() in UNBREAKABLE_WALL_CLASSES
        )
    ]
    multi_axis_richness = min(1.0, len(active_axes) / 4.0)
    cand_as_record = {
        "problem_id": pid,
        "domain": domain,
        "desk": desk,
        "title": title,
        "description": description,
        "signature_vector": sig_vec,
        "outcome": "PARTIAL_CONTOUR",
    }
    transfers = detect_cross_domain_transfers(cand_as_record, transfer_pool, min_similarity=0.45, max_results=5)
    if config.use_connection_field:
        bary_sim = max(0.0, _cosine(sig_vec, state["barycenter_7d"]))
        if transfers:
            best_tr = max(t["transfer_score"] for t in transfers)
            cross_bonus = 0.14 if any(t["cross_disciplinary"] for t in transfers) else 0.0
            connection_pot = min(1.0, 0.35 * multi_axis_richness + 0.35 * min(1.0, best_tr) + 0.16 * bary_sim + cross_bonus)
        else:
            connection_pot = min(1.0, 0.55 * multi_axis_richness + 0.30 * bary_sim + (0.15 if domain == "physics" else 0.0))
    else:
        connection_pot = min(1.0, 0.65 * multi_axis_richness)

    # 3. Contour Info Gain (novelty relative to mapped contours)
    known_ids = {str(c.get("problem_id", "")): c for c in ledger_cards}
    matched_rec = known_ids.get(pid)
    if matched_rec is None:
        for alt_id in sorted(alias_family):
            if alt_id in known_ids:
                matched_rec = known_ids[alt_id]
                break

    if matched_rec is not None:
        existing_outcome = str(matched_rec.get("outcome", "")).upper()
        if existing_outcome in {"PROVED", "REFUTED"}:
            info_gain = 0.05
        elif existing_outcome == "OBSTRUCTED_GAP":
            info_gain = 0.10
        else:
            info_gain = 0.55
    else:
        valid_known_vecs = [
            v for c in ledger_cards if (v := _parse_valid_sig_vec(c.get("signature_vector"))) is not None
        ]
        max_sim_known = max((_cosine(sig_vec, v) for v in valid_known_vecs), default=0.0)
        novelty = max(0.0, 1.0 - 0.65 * max_sim_known)
        legibility = min(1.0, mapped["signature"]["signal_strength"] / 2.2)
        info_gain = min(1.0, 0.60 * novelty + 0.40 * legibility)

    # 4. Model Gap Leverage (safely skipping missing or invalid vectors)
    model_gap_vecs = [
        v
        for c in ledger_cards
        if str(c.get("obstruction_class", "")).upper() == "MODEL_TACTIC_GAP"
        and (v := _parse_valid_sig_vec(c.get("signature_vector"))) is not None
    ]
    if model_gap_vecs:
        model_gap_leverage = max(0.0, min(1.0, max(_cosine(sig_vec, v) for v in model_gap_vecs)))
    else:
        model_gap_leverage = max(0.0, min(1.0, mapped["signature"]["axis_map"].get("D7_ConstructiveProofShape", 0.3)))

    # 5. Oracle Bandwidth
    if closure_modules is not None and closure_modules > 1024:
        oracle_bw = 0.05
    elif closure_modules is not None and closure_modules <= 128:
        oracle_bw = 0.95
    elif oracle_kind in {"physlib_lean4", "axqm_lean4", "local_lean4_zero_import"}:
        oracle_bw = 0.92
    else:
        oracle_bw = 0.78
    if active_claims > 0:
        oracle_bw = min(oracle_bw, max(0.20, oracle_bw - 0.15 * min(3, active_claims)))

    # 6. Smooth 7D Metadynamics Wall-Repulsion Field (Michaelis-Menten capped)
    min_wall_dist = 2.0
    nearest_wall_id = "none"
    wall_kernel_pen = 0.0
    for wb in state["wall_barriers"]:
        d = _angular_dist(sig_vec, wb["vector"])
        if d < min_wall_dist:
            min_wall_dist = d
            nearest_wall_id = wb["problem_id"]
        if config.use_wall_repulsion and config.use_smooth_wall_kernel:
            wall_kernel_pen += wb["severity"] * math.exp(-0.5 * (d / config.wall_kernel_sigma) ** 2)
    smooth_wall_penalty = (
        config.wall_kernel_weight * (wall_kernel_pen / (1.0 + wall_kernel_pen))
        if (config.use_wall_repulsion and config.use_smooth_wall_kernel)
        else 0.0
    )

    # 7. Smooth Local Summit Saturation Deflation (Michaelis-Menten capped)
    sat_sum = 0.0
    nearest_peak_id = "none"
    sat_min_dist = 2.0
    if config.use_saturation and config.use_smooth_sat_kernel:
        for pk in proved_peaks:
            d = _angular_dist(sig_vec, pk["vector"])
            if d < sat_min_dist:
                sat_min_dist = d
                nearest_peak_id = pk["problem_id"]
            sat_sum += math.exp(-0.5 * (d / config.saturation_kernel_sigma) ** 2)
    elif proved_peaks:
        for pk in proved_peaks:
            d = _angular_dist(sig_vec, pk["vector"])
            if d < sat_min_dist:
                sat_min_dist = d
                nearest_peak_id = pk["problem_id"]
    smooth_sat_penalty = (
        config.saturation_kernel_weight * (sat_sum / (1.0 + sat_sum))
        if (config.use_saturation and config.use_smooth_sat_kernel)
        else 0.0
    )

    # Exact-match penalties
    exact_penalty = 0.0
    wall_reason = "none"
    prior_verdict = str(candidate.get("prior_verdict") or "").upper()
    if matched_rec is not None:
        out = str(matched_rec.get("outcome", "")).upper()
        obs = str(matched_rec.get("obstruction_class", "")).upper()
        if out in {"PROVED", "REFUTED"} and config.use_saturation:
            exact_penalty = config.exact_proved_penalty
            wall_reason = f"already_{out.lower()}"
        elif out == "OBSTRUCTED_GAP" and obs in UNBREAKABLE_WALL_CLASSES and config.use_wall_repulsion:
            exact_penalty = config.exact_wall_penalty
            wall_reason = f"known_wall:{obs}"
        elif out == "OBSTRUCTED_GAP" and obs == "API_OR_THEORY_CUT_MISSING":
            wall_reason = "partial_theory_cut_missing_no_exact_wall_pen"
        elif out == "PARTIAL_CONTOUR" and obs == "COMBINATORIAL_EXPLOSION" and config.use_wall_repulsion:
            exact_penalty = 0.35
            wall_reason = "needs_new_theory_cut_first"
    elif prior_verdict == "ACCEPTED_VERIFIED" and config.use_saturation:
        exact_penalty = config.exact_proved_penalty
        wall_reason = "genesis_already_accepted"
    elif prior_verdict == "HARD_NO_GO" and config.use_wall_repulsion:
        exact_penalty = config.exact_wall_penalty
        wall_reason = "genesis_hard_no_go"
    elif prior_verdict == "NEEDS_DEEPER_THEORY_CUT" and config.use_wall_repulsion:
        exact_penalty = 0.35
        wall_reason = "genesis_needs_deeper_theory_cut"

    # Always apply CI closure limit penalty independently so ledger-present candidates cannot bypass it.
    if closure_modules is not None and closure_modules > 1024 and config.use_wall_repulsion:
        if exact_penalty < 0.70:
            exact_penalty = 0.70
            wall_reason = f"ci_closure_exceeds_1024:{closure_modules}"

    if wall_reason == "none" and smooth_wall_penalty >= 0.18:
        wall_reason = f"neighbor_wall_field:{nearest_wall_id}"
    elif wall_reason == "none" and smooth_sat_penalty >= 0.18:
        wall_reason = f"neighbor_peak_saturated:{nearest_peak_id}"

    pos_score = (
        config.skyline_weight * skyline_gain
        + config.connection_weight * connection_pot
        + config.info_gain_weight * info_gain
        + config.model_gap_weight * model_gap_leverage
        + config.oracle_bw_weight * oracle_bw
    )
    total_penalty = exact_penalty + smooth_wall_penalty + smooth_sat_penalty
    if not (math.isfinite(pos_score) and math.isfinite(total_penalty)):
        raise ValueError(f"Non-finite score detected while evaluating {pid}")
    cev_v2_score = round(max(0.0, pos_score - total_penalty), 6)

    return {
        "problem_id": pid,
        "domain": domain,
        "desk": desk,
        "title": title,
        "cev_v2_score": cev_v2_score,
        "points_weight": 0.0,
        "components": {
            "skyline_gain": round(skyline_gain, 6),
            "connection_potential": round(connection_pot, 6),
            "info_gain": round(info_gain, 6),
            "model_gap_leverage": round(model_gap_leverage, 6),
            "oracle_bandwidth": round(oracle_bw, 6),
            "exact_penalty": round(exact_penalty, 6),
            "smooth_wall_penalty": round(smooth_wall_penalty, 6),
            "smooth_sat_penalty": round(smooth_sat_penalty, 6),
        },
        "geometry": {
            "best_launch_peak": best_launch_pid,
            "nearest_proved_dist_7d": round(nearest_peak_dist, 6),
            "nearest_wall_id": nearest_wall_id,
            "nearest_wall_dist_7d": round(min_wall_dist, 6),
            "gap_magnitude": gap_mag,
        },
        "wall_reason": wall_reason,
        "best_flagship_core": mapped["best_flagship_core"],
        "cross_domain_transfers": transfers[:3],
    }


def capture_and_rank_cev_v2(
    candidates: Sequence[Mapping[str, Any]],
    ledger_cards: Sequence[Mapping[str, Any]] = (),
    config: CEVv2Config = DEFAULT_CEV_V2_CONFIG,
    top_k: Optional[int] = None,
) -> Dict[str, Any]:
    """Rank all candidates by CEV v2 Dual-Envelope Skyline + Potential-Connection."""
    if top_k is not None and (isinstance(top_k, bool) or not isinstance(top_k, int) or top_k < 0):
        raise ValueError(f"top_k must be a non-negative int or None, got {top_k!r}")
    state = compute_peak_field_state(ledger_cards)
    scored = [score_problem_cev_v2(c, ledger_cards=ledger_cards, field_state=state, config=config) for c in candidates]
    scored.sort(key=lambda item: (-item["cev_v2_score"], item["problem_id"]))
    selected = scored[:top_k] if top_k is not None else scored

    receipt_payload = [
        {"problem_id": s["problem_id"], "cev_v2_score": s["cev_v2_score"], "components": s["components"]}
        for s in selected
    ]
    receipt_sha = hashlib.sha256(
        json.dumps(receipt_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    return {
        "schema_version": "cev_v2_dual_envelope_skyline_queue_v2",
        "points_weight": 0.0,
        "field_state_summary": {
            "proved_peak_count": state["proved_peak_count"],
            "wall_barrier_count": state["wall_barrier_count"],
            "partial_ridge_count": state["partial_ridge_count"],
            "skipped_invalid_cards": state["skipped_invalid_cards"],
            "total_peak_mass": state["total_peak_mass"],
            "barycenter_7d": state["barycenter_7d"],
            "barycenter_confined": state["barycenter_confined"],
        },
        "total_candidates_evaluated": len(candidates),
        "ranked_queue": selected,
        "receipt_sha256": receipt_sha,
    }


def _summarize_top_k(
    ranked_items: Sequence[Mapping[str, Any]],
    k: int,
    field_state: Mapping[str, Any],
    ledger_cards: Sequence[Mapping[str, Any]],
    cand_by_id: Mapping[str, Mapping[str, Any]],
) -> Dict[str, Any]:
    """Evaluate top-k items using IDENTICAL full-field candidate embeddings for v1 and v2."""
    top = list(ranked_items[:k])
    domains: Dict[str, int] = {}
    wall_dists: List[float] = []
    peak_dists: List[float] = []
    neighbor_wall_hits = 0
    exact_proved_hits = 0
    known_map = {str(c.get("problem_id", "")): str(c.get("outcome", "")).upper() for c in ledger_cards}

    for item in top:
        dom = str(item.get("domain", "math"))
        domains[dom] = domains.get(dom, 0) + 1
        pid = str(item["problem_id"])
        if any(known_map.get(alt_id) == "PROVED" for alt_id in _alias_family(pid)):
            exact_proved_hits += 1
        raw_cand = cand_by_id.get(pid)
        if raw_cand is not None:
            _, uvec = _candidate_signature_vector(raw_cand)
            wd = min((_angular_dist(uvec, wb["vector"]) for wb in field_state["wall_barriers"]), default=2.0)
            pd = min((_angular_dist(uvec, pk["vector"]) for pk in field_state["proved_peaks"]), default=2.0)
        elif item.get("geometry"):
            wd = float(item["geometry"]["nearest_wall_dist_7d"])
            pd = float(item["geometry"]["nearest_proved_dist_7d"])
        else:
            _, uvec = _candidate_signature_vector(item)
            wd = min((_angular_dist(uvec, wb["vector"]) for wb in field_state["wall_barriers"]), default=2.0)
            pd = min((_angular_dist(uvec, pk["vector"]) for pk in field_state["proved_peaks"]), default=2.0)
        wall_dists.append(wd)
        peak_dists.append(pd)
        if wd < 0.25:
            neighbor_wall_hits += 1

    return {
        "k": len(top),
        "top_ids": [it["problem_id"] for it in top],
        "domain_counts": domains,
        "exact_proved_stalls": exact_proved_hits,
        "neighbor_wall_hits_dist_lt_0_25": neighbor_wall_hits,
        "mean_dist_to_nearest_wall_7d": round(sum(wall_dists) / max(1, len(wall_dists)), 6),
        "mean_dist_to_nearest_peak_7d": round(sum(peak_dists) / max(1, len(peak_dists)), 6),
    }


def run_cev_v2_ablation(orchestrator_root: Path) -> Dict[str, Any]:
    """Run controlled apples-to-apples 4-way offline ablation on the live ProblemContourLedger."""
    ledger_path = orchestrator_root / "datasets" / "problem_contour_ledger_v1.jsonl"
    ledger_cards = load_contour_ledger(ledger_path)
    pool = build_dual_domain_candidate_pool(orchestrator_root)
    augmented_pool = list(pool) + [
        {
            "problem_id": "synth-neighbor-of-zfc-wall-probe",
            "domain": "math",
            "desk": "brownian-buried-points",
            "title": "Brownian Buried Points Marked Closure Variant B (SLE6 Descriptive Set Theory)",
            "description": "Analytic coanalytic Sigma^1_2 Borel hierarchy marked closure wall for 2D planar Brownian buried points and SLE6 random curves in ZFC.",
            "tags": ["brownian-buried-points", "zfc", "sigma1_2", "sle6", "descriptive_set_theory"],
            "oracle_kind": "goldbach_lean4",
            "points": 999999,
        },
        {
            "problem_id": "synth-neighbor-of-proved-peak-probe",
            "domain": "math",
            "desk": "quasicrystal-holography",
            "title": "Hat Monotile 4D<->2D Cut-and-Project Bijection Variant B",
            "description": "Discrete algebraic Z[phi] 4D bulk to 2D boundary lifting, Smith-Myers-Kaplan HTPF substitution phi^4 Perron vector, Z2 chirality flip holonomy obstruction, and window erasure recovery.",
            "tags": ["hat_monotile", "holography", "4d_to_2d", "zphi", "chirality_flip", "zero_axiom"],
            "oracle_kind": "local_lean4_zero_import",
            "closure_modules": 20,
            "points": 500000,
        },
        {
            "problem_id": "synth-unmapped-cross-domain-peak-probe",
            "domain": "physics",
            "desk": "physlib",
            "title": "Dual-Envelope Heat-Smoothed Gauge-Connection Holonomy & Truncated Optimal Transport",
            "description": "Formalize upper concave envelope duality, discrete heat-kernel smoothing, and non-trivial holonomy gauge curvature on finite simplicial gauge bundles with constructive Lean 4 certificates.",
            "tags": ["duality", "cohomology", "holonomy", "heat", "laplacian", "constructive", "physlib"],
            "oracle_kind": "physlib_lean4",
            "closure_modules": 40,
            "points": 1,
        },
    ]
    cand_by_id = {str(c["problem_id"]): c for c in augmented_pool}

    state = compute_peak_field_state(ledger_cards)
    v1 = capture_and_rank_problems(augmented_pool, ledger_cards=ledger_cards)
    v2_full = capture_and_rank_cev_v2(augmented_pool, ledger_cards=ledger_cards, config=DEFAULT_CEV_V2_CONFIG)
    v2_no_sat = capture_and_rank_cev_v2(
        augmented_pool,
        ledger_cards=ledger_cards,
        config=CEVv2Config(use_smooth_sat_kernel=False),
    )
    v2_no_rep = capture_and_rank_cev_v2(
        augmented_pool,
        ledger_cards=ledger_cards,
        config=CEVv2Config(use_smooth_wall_kernel=False),
    )

    perturbed = [
        {**c, "points": (10 ** 9 if i % 2 == 0 else 0), "score_hint": (10 ** 9 if i % 2 == 1 else 0)}
        for i, c in enumerate(augmented_pool)
    ]
    v2_pert = capture_and_rank_cev_v2(perturbed, ledger_cards=ledger_cards, config=DEFAULT_CEV_V2_CONFIG)
    max_delta = max(
        abs(a["cev_v2_score"] - b["cev_v2_score"])
        for a, b in zip(v2_full["ranked_queue"], v2_pert["ranked_queue"])
    )
    rank_exact = [a["problem_id"] for a in v2_full["ranked_queue"]] == [b["problem_id"] for b in v2_pert["ranked_queue"]]

    def _rank_of(items: Sequence[Mapping[str, Any]], pid: str) -> int:
        for idx, it in enumerate(items, start=1):
            if it["problem_id"] == pid:
                return idx
        return -1

    def _score_of(items: Sequence[Mapping[str, Any]], pid: str, key: str = "cev_v2_score") -> float:
        for it in items:
            if it["problem_id"] == pid:
                return float(it[key])
        return -1.0

    wall_probe = "synth-neighbor-of-zfc-wall-probe"
    peak_probe = "synth-neighbor-of-proved-peak-probe"
    fresh_probe = "synth-unmapped-cross-domain-peak-probe"

    report = {
        "schema_version": "phase10_cev_v2_ablation_v2",
        "ledger_cards_loaded": len(ledger_cards),
        "candidates_evaluated": len(augmented_pool),
        "points_weight": 0.0,
        "points_perturbation_max_delta": max_delta,
        "points_perturbation_rank_exact": rank_exact,
        "methodology_notes": {
            "top_k_embedding_parity": "Identical full-field (title+description+desk+tags+lean_statement) vectors used for BOTH CEV v1 and CEV v2.",
            "vantage_peak_angle_deg": 45.0,
            "kernel_cap_note": "Michaelis-Menten caps static smooth penalties (<0.52 wall, <0.45 sat), distinct from Lean M28 Theorem 12 unbounded linear barrier.",
            "v1_vs_v2_confound_note": "v1 vs v2 also differ in axis weights (0.28/0.24/0.20/0.16/0.12 vs 0.30/0.24/0.20/0.14/0.12), exact_wall_penalty (0.75 vs 0.78), and alias lookup in info_gain (fixed in v2); smooth-kernel ablations isolate one switch at a time.",
            "synthetic_probe_bias_note": "synth-unmapped-cross-domain-peak-probe contains dual-envelope/holonomy terms by construction; treat real top-5 candidates as primary evidence.",
        },
        "field_state_summary": v2_full["field_state_summary"],
        "synthetic_probes": {
            "wall_neighbor_probe_rank": {
                "cev_v1": _rank_of(v1["ranked_queue"], wall_probe),
                "cev_v2_no_smooth_wall": _rank_of(v2_no_rep["ranked_queue"], wall_probe),
                "cev_v2_full": _rank_of(v2_full["ranked_queue"], wall_probe),
                "score_no_smooth_wall": _score_of(v2_no_rep["ranked_queue"], wall_probe),
                "score_full": _score_of(v2_full["ranked_queue"], wall_probe),
            },
            "proved_peak_neighbor_probe_rank": {
                "cev_v1": _rank_of(v1["ranked_queue"], peak_probe),
                "cev_v2_no_smooth_sat": _rank_of(v2_no_sat["ranked_queue"], peak_probe),
                "cev_v2_full": _rank_of(v2_full["ranked_queue"], peak_probe),
                "score_no_smooth_sat": _score_of(v2_no_sat["ranked_queue"], peak_probe),
                "score_full": _score_of(v2_full["ranked_queue"], peak_probe),
            },
            "fresh_cross_domain_peak_probe_rank": {
                "cev_v1": _rank_of(v1["ranked_queue"], fresh_probe),
                "cev_v2_no_smooth_sat": _rank_of(v2_no_sat["ranked_queue"], fresh_probe),
                "cev_v2_full": _rank_of(v2_full["ranked_queue"], fresh_probe),
            },
        },
        "top5_comparison": {
            "cev_v1": _summarize_top_k(v1["ranked_queue"], 5, state, ledger_cards, cand_by_id),
            "cev_v2_no_smooth_sat": _summarize_top_k(v2_no_sat["ranked_queue"], 5, state, ledger_cards, cand_by_id),
            "cev_v2_no_smooth_wall": _summarize_top_k(v2_no_rep["ranked_queue"], 5, state, ledger_cards, cand_by_id),
            "cev_v2_full": _summarize_top_k(v2_full["ranked_queue"], 5, state, ledger_cards, cand_by_id),
        },
        "cev_v2_full_top10": v2_full["ranked_queue"][:10],
        "cev_v2_receipt_sha256": v2_full["receipt_sha256"],
    }
    report["ablation_sha256"] = hashlib.sha256(
        json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return report


def main() -> int:
    orch_root = Path(__file__).resolve().parents[1]
    report = run_cev_v2_ablation(orch_root)
    out_path = orch_root / "results" / "phase10_cev_v2_ablation.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(
        json.dumps(
            {
                "ledger_cards": report["ledger_cards_loaded"],
                "candidates": report["candidates_evaluated"],
                "points_perturbation_max_delta": report["points_perturbation_max_delta"],
                "points_perturbation_rank_exact": report["points_perturbation_rank_exact"],
                "synthetic_probes": report["synthetic_probes"],
                "top5_wall_hits": {
                    k: v["neighbor_wall_hits_dist_lt_0_25"]
                    for k, v in report["top5_comparison"].items()
                },
                "top5_proved_stalls": {
                    k: v["exact_proved_stalls"]
                    for k, v in report["top5_comparison"].items()
                },
                "top5_mean_wall_dist": {
                    k: v["mean_dist_to_nearest_wall_7d"]
                    for k, v in report["top5_comparison"].items()
                },
                "cev_v2_full_top5_ids": report["top5_comparison"]["cev_v2_full"]["top_ids"],
                "ablation_sha256": report["ablation_sha256"],
            },
            indent=2,
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
