"""Phase 9.2 Capability-Driven Problem Capture Engine (v3.3.0 — Zero Points Weight).

Replaces leaderboard point-chasing with a 5-axis Cognitive Expansion Value (CEV)
priority queue across BOTH public mathematics (`goldbach.tech` 38 desks) and
theoretical physics (`Physlib`, `AxQM`, `Lean4PHYS`).

STRICT INVARIANT:
  The external `points` / `score_hint` field is NEVER used in CEV computation
  (`points_weight == 0.0`). Perturbing `points` arbitrarily MUST leave every
  CEV score and priority rank byte-for-byte identical.

Five Cognitive Expansion Axes (Default Plan Weights):
  1. CoreStretch (0.28): Resonance & gap-pull on flagship expanding cores (`M24`, `M25`, `M26`)
     and structural breadth across `M01`–`M18`.
  2. TransferPotential (0.24): Multi-axis structural richness + cross-domain/cross-desk
     morphism similarity against existing `ProblemContourLedger` entries.
  3. ContourInfoGain (0.20): Novelty of structural boundary vs. already-mapped contours
     (rewards probing unmapped frontiers rather than repeating solved or walled regions).
  4. ModelGapLeverage (0.16): Direct overlap with active `MODEL_TACTIC_GAP` contours
     (e.g., `H-LoRA v4` red-blue judgment, structural induction, char-p/modular, statmech).
  5. OracleBandwidth (0.12): Fast deterministic external Lean 4 / Physlib / AxQM feedback
     tractability (closure <= 1024, clean imports, local verifiability).
  - RedundantWallPenalty: Demotes problems already proven to hit known unbreakable walls
    (ZFC Sigma^1_2, CI closure > 1024, proven open-frontier equivalences) so compute
    always flows toward genuine capability expansion.
"""

from __future__ import annotations

import hashlib
import time
import json
import math
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence

from orchestrator.gap_contour_transfer_engine import (
    load_contour_ledger,
    seed_historical_contour_ledger,
)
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


@dataclass(frozen=True)
class CEVWeights:
    """5-axis Cognitive Expansion Value weights (points weight is hard-locked to 0.0)."""

    core_stretch: float = 0.28
    transfer_potential: float = 0.24
    contour_info_gain: float = 0.20
    model_gap_leverage: float = 0.16
    oracle_bandwidth: float = 0.12
    points_weight: float = 0.0

    def __post_init__(self) -> None:
        if self.points_weight != 0.0:
            raise ValueError("CEVWeights.points_weight MUST remain strictly 0.0 (decoupled from leaderboard points).")
        total = (
            self.core_stretch
            + self.transfer_potential
            + self.contour_info_gain
            + self.model_gap_leverage
            + self.oracle_bandwidth
        )
        if abs(total - 1.0) > 1e-6:
            raise ValueError(f"5-axis CEV weights must sum to 1.0, got {total}")


DEFAULT_CEV_WEIGHTS = CEVWeights()


def _cosine(a: Sequence[float], b: Sequence[float]) -> float:
    na = math.sqrt(sum(x * x for x in a))
    nb = math.sqrt(sum(y * y for y in b))
    if na <= 1e-12 or nb <= 1e-12:
        return 0.0
    return sum(x * y for x, y in zip(a, b)) / (na * nb)


def score_problem_cev(
    candidate: Mapping[str, Any],
    ledger_cards: Sequence[Mapping[str, Any]] = (),
    weights: CEVWeights = DEFAULT_CEV_WEIGHTS,
) -> Dict[str, Any]:
    """Compute the 5-axis Cognitive Expansion Value (CEV) of one candidate problem.

    Notice: `candidate.get("points")` and `candidate.get("score_hint")` are intentionally
    NEVER read during scoring — ensuring mathematical invariance to point perturbations.
    """
    pid = str(candidate.get("problem_id") or candidate.get("id") or "unknown")
    domain = str(candidate.get("domain") or "math").lower()
    desk = str(candidate.get("desk") or candidate.get("problem") or "unknown").lower()
    title = str(candidate.get("title") or pid)
    description = str(candidate.get("description") or candidate.get("summary") or title)
    tags = list(candidate.get("tags") or ())
    lean_stmt = str(candidate.get("lean_statement") or "")
    closure_modules = candidate.get("closure_modules")
    oracle_kind = str(candidate.get("oracle_kind") or ("physlib_lean4" if domain == "physics" else "goldbach_lean4")).lower()
    active_claims = int(candidate.get("active_claims") or 0)

    # Map candidate into 7D cognitive-core structural space
    mapped = map_problem_to_core_modules(
        problem_id=pid,
        description=f"{title} {description} {desk}",
        tags=tags,
        lean_statement=lean_stmt,
        top_k=5,
    )
    sig_vec = mapped["signature"]["vector"]
    active_axes = mapped["signature"]["active_axes"]
    flagship_res = mapped["flagship_resonance"]
    max_flagship = max(flagship_res.values()) if flagship_res else 0.0
    gap_mag = float(mapped["gap_magnitude"])

    # 1. CoreStretch (0..1): stretches M24/M25/M26 flagship cores + pulls beyond static envelope
    # Peak value occurs when flagship resonance is strong AND non-trivial gap pull exists
    gap_stretch_bonus = min(1.0, gap_mag / 0.45)
    core_stretch = min(1.0, 0.72 * max_flagship + 0.28 * gap_stretch_bonus)

    # 2. TransferPotential (0..1): multi-axis richness + live cross-domain transfers against ledger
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
    transfers = detect_cross_domain_transfers(cand_as_record, ledger_cards, min_similarity=0.45, max_results=5)
    if transfers:
        best_tr = max(t["transfer_score"] for t in transfers)
        cross_disc_bonus = 0.15 if any(t["cross_disciplinary"] for t in transfers) else 0.0
        transfer_potential = min(1.0, 0.45 * multi_axis_richness + 0.45 * min(1.0, best_tr) + cross_disc_bonus)
    else:
        transfer_potential = min(1.0, 0.65 * multi_axis_richness + 0.15 * (1.0 if domain == "physics" else 0.0))

    # 3. ContourInfoGain (0..1): novelty relative to already-mapped contours + unmapped boundary discovery
    known_ids = {str(c.get("problem_id", "")): c for c in ledger_cards}
    if pid in known_ids:
        existing_outcome = str(known_ids[pid].get("outcome", "")).upper()
        if existing_outcome in {"PROVED", "REFUTED"}:
            contour_info_gain = 0.05
        elif existing_outcome == "OBSTRUCTED_GAP":
            contour_info_gain = 0.10
        else:
            # PARTIAL_CONTOUR still has refinement room if we apply new M24-M26 tools
            contour_info_gain = 0.55
    else:
        max_sim_to_known = 0.0
        for c in ledger_cards:
            cvec = c.get("signature_vector")
            if cvec:
                max_sim_to_known = max(max_sim_to_known, _cosine(sig_vec, cvec))
        # Sweet spot: structurally legible (not pure noise) yet probing an unmapped contour
        novelty = max(0.0, 1.0 - 0.65 * max_sim_to_known)
        legibility = min(1.0, mapped["signature"]["signal_strength"] / 2.2)
        contour_info_gain = min(1.0, 0.60 * novelty + 0.40 * legibility)

    # 4. ModelGapLeverage (0..1): alignment with active MODEL_TACTIC_GAP cards in ledger
    model_gap_cards = [
        c for c in ledger_cards if str(c.get("obstruction_class", "")).upper() == "MODEL_TACTIC_GAP"
    ]
    model_gap_cards = [c for c in model_gap_cards if c.get("signature_vector")]
    if model_gap_cards:
        max_gap_sim = max(
            _cosine(sig_vec, c["signature_vector"]) for c in model_gap_cards if c.get("signature_vector")
        )
        model_gap_leverage = min(1.0, max_gap_sim)
    else:
        # Fallback: reward constructive proof shapes & red-blue discrimination axes
        model_gap_leverage = min(1.0, mapped["signature"]["axis_map"].get("D7_ConstructiveProofShape", 0.3))

    # 5. OracleBandwidth (0..1): fast zero-hallucination local/remote Lean 4 feedback loop
    if closure_modules is not None and int(closure_modules) > 1024:
        oracle_bandwidth = 0.05
    elif closure_modules is not None and int(closure_modules) <= 128:
        oracle_bandwidth = 0.95
    elif oracle_kind in {"physlib_lean4", "axqm_lean4", "local_lean4_zero_import"}:
        oracle_bandwidth = 0.92
    else:
        oracle_bandwidth = 0.78
    if active_claims > 0:
        oracle_bandwidth = max(0.20, oracle_bandwidth - 0.15 * min(3, active_claims))

    # Canonical cross-alias lookup so historical ledger slugs (`PHYS-P9-01`..`04`) match pool IDs cleanly
    _CANONICAL_ALIASES: Dict[str, str] = {
        "physlib-issue-1893-poisson-bracket-jacobi": "PHYS-P9-01",
        "physlib-issue-438-pati-salam-gauge-anomaly": "PHYS-P9-02",
        "axqm-pauli-clifford-stabilizer-symplectic": "PHYS-P9-03",
        "physlib-fibonacci-quasicrystal": "PHYS-P9-04",
    }
    alias_pid = _CANONICAL_ALIASES.get(pid)
    matched_rec = known_ids.get(pid) or (known_ids.get(alias_pid) if alias_pid else None)

    # Redundant Wall Penalty: avoid repeatedly colliding with already-proved unbreakable walls
    redundant_wall_penalty = 0.0
    wall_reason = "none"
    prior_verdict = str(candidate.get("prior_verdict") or "").upper()
    if matched_rec is not None:
        rec = matched_rec
        out = str(rec.get("outcome", "")).upper()
        obs = str(rec.get("obstruction_class", "")).upper()
        if out in {"PROVED", "REFUTED"}:
            redundant_wall_penalty = 0.85
            wall_reason = f"already_{out.lower()}"
        elif out == "OBSTRUCTED_GAP" and obs in {
            "LOGIC_ZFC_WALL",
            "CI_CLOSURE_LIMIT",
            "OPEN_FRONTIER_EQUIVALENCE",
            "NUMERICAL_LOWER_BOUND_WALL",
            "API_OR_THEORY_CUT_MISSING",
        }:
            redundant_wall_penalty = 0.75
            wall_reason = f"known_wall:{obs}"
        elif out == "PARTIAL_CONTOUR" and obs == "COMBINATORIAL_EXPLOSION":
            redundant_wall_penalty = 0.35
            wall_reason = "needs_new_theory_cut_first"
    elif prior_verdict == "ACCEPTED_VERIFIED":
        redundant_wall_penalty = 0.85
        wall_reason = "genesis_already_accepted"
    elif prior_verdict == "HARD_NO_GO":
        redundant_wall_penalty = 0.75
        wall_reason = "genesis_hard_no_go"
    elif prior_verdict == "NEEDS_DEEPER_THEORY_CUT":
        redundant_wall_penalty = 0.35
        wall_reason = "genesis_needs_deeper_theory_cut"
    elif closure_modules is not None and int(closure_modules) > 1024:
        redundant_wall_penalty = 0.70
        wall_reason = f"ci_closure_exceeds_1024:{closure_modules}"

    raw_cev = (
        weights.core_stretch * core_stretch
        + weights.transfer_potential * transfer_potential
        + weights.contour_info_gain * contour_info_gain
        + weights.model_gap_leverage * model_gap_leverage
        + weights.oracle_bandwidth * oracle_bandwidth
        - redundant_wall_penalty
    )
    cev_score = round(max(0.0, raw_cev), 6)

    return {
        "problem_id": pid,
        "domain": domain,
        "desk": desk,
        "title": title,
        "cev_score": cev_score,
        "points_weight": 0.0,
        "axes_breakdown": {
            "core_stretch": round(core_stretch, 6),
            "transfer_potential": round(transfer_potential, 6),
            "contour_info_gain": round(contour_info_gain, 6),
            "model_gap_leverage": round(model_gap_leverage, 6),
            "oracle_bandwidth": round(oracle_bandwidth, 6),
            "redundant_wall_penalty": round(redundant_wall_penalty, 6),
        },
        "wall_reason": wall_reason,
        "best_flagship_core": mapped["best_flagship_core"],
        "flagship_resonance": flagship_res,
        "top_modules": [m["module_id"] for m in mapped["top_modules"][:4]],
        "gap_magnitude": mapped["gap_magnitude"],
        "uncovered_axes": mapped["uncovered_axes"],
        "cross_domain_transfers": transfers[:3],
    }


def dispatch_rejection(item: Mapping[str, Any]) -> Optional[str]:
    """Require positive evidence. A high CEV alone never authorizes execution."""
    if item.get("open") is not True:
        return "open_not_confirmed"
    if item.get("hard_flag") is not False:
        return "hard_or_unknown"
    users = item.get("reported_users")
    if type(users) is not int or users != 0 or item.get("active_claims", 0) != 0:
        return "contested_or_unknown"
    if item.get("missing_local_imports") != [] or not isinstance(item.get("imports"), list):
        return "dependencies_unconfirmed"
    if not str(item.get("statement") or "").strip():
        return "missing_statement"
    if item.get("is_root") or not (item.get("generated") is True or
                                   item.get("finite_decidable") is True):
        return "no_decomposition_evidence"
    return None


def capture_and_rank_problems(
    candidates: Sequence[Mapping[str, Any]],
    ledger_cards: Sequence[Mapping[str, Any]] = (),
    weights: CEVWeights = DEFAULT_CEV_WEIGHTS,
    top_k: Optional[int] = None,
) -> Dict[str, Any]:
    """Rank all math & physics candidates strictly by 5-axis CEV (0% leaderboard points)."""
    scored = []
    for candidate in candidates:
        score = score_problem_cev(candidate, ledger_cards=ledger_cards, weights=weights)
        reason = dispatch_rejection(candidate)
        if score["wall_reason"] != "none":
            reason = score["wall_reason"]
        score["dispatch_rejection"] = reason
        scored.append(score)
    scored.sort(key=lambda item: (-item["cev_score"], item["problem_id"]))
    eligible = [x for x in scored if x["dispatch_rejection"] is None]
    selected = scored[:top_k] if top_k is not None else scored

    receipt_payload = [
        {"problem_id": s["problem_id"], "cev_score": s["cev_score"], "axes": s["axes_breakdown"], "rejection": s["dispatch_rejection"]}
        for s in selected
    ]
    receipt_sha = hashlib.sha256(
        json.dumps(receipt_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    return {
        "schema_version": "capability_expansion_capture_queue_v1",
        "points_weight": 0.0,
        "weights": {
            "core_stretch": weights.core_stretch,
            "transfer_potential": weights.transfer_potential,
            "contour_info_gain": weights.contour_info_gain,
            "model_gap_leverage": weights.model_gap_leverage,
            "oracle_bandwidth": weights.oracle_bandwidth,
            "points_weight": 0.0,
        },
        "total_candidates_evaluated": len(candidates),
        "ranked_queue": selected,  # research backlog, including long shots
        "dispatch_queue": eligible[:top_k] if top_k is not None else eligible,
        "receipt_sha256": receipt_sha,
    }


def build_dual_domain_candidate_pool(orchestrator_root: Path) -> List[Dict[str, Any]]:
    """Assemble real open candidates across Math (goldbach.tech desks) and Physics (Physlib/AxQM)."""
    pool: List[Dict[str, Any]] = [
        # --- Theoretical Physics high-CEV real targets (Physlib / AxQM / Quasicrystal HQEC) ---
        {
            "problem_id": "physlib-issue-1893-poisson-bracket-jacobi",
            "domain": "physics",
            "desk": "physlib",
            "title": "Classical Hamiltonian Mechanics: Poisson Bracket Antisymmetry, Leibniz & Jacobi Identity",
            "description": "Formalize Poisson bracket Lie algebra Jacobi identity and symplectic 2-form invariance on phase space, directly transferring M09 Lie Jacobi and M11 SL2 symplectic invariants into Physlib.",
            "tags": ["physlib", "poisson_bracket", "jacobi", "symplectic", "hamiltonian", "lie_bracket"],
            "oracle_kind": "physlib_lean4",
            "closure_modules": 48,
        },
        {
            "problem_id": "physlib-issue-438-pati-salam-gauge-anomaly",
            "domain": "physics",
            "desk": "physlib",
            "title": "BSM Gauge Theory: Pati-Salam SU(4)xSU(2)xSU(2) Representation & Anomaly Cancellation",
            "description": "Verify Pati-Salam gauge group representation charges and anomaly cancellation invariants, testing M13 group representations and M26 COTG cohomology flux transfer to particle physics.",
            "tags": ["physlib", "pati_salam", "gauge_group", "representation", "anomaly", "cohomology"],
            "oracle_kind": "physlib_lean4",
            "closure_modules": 64,
        },
        {
            "problem_id": "axqm-pauli-clifford-stabilizer-symplectic",
            "domain": "physics",
            "desk": "axqm",
            "title": "Quantum Information: Pauli-Clifford Algebra, Commutator Flux & Stabilizer Group Projection",
            "description": "Formalize multi-qubit Pauli commutation via Z2 symplectic form, projective phase H2 cocycle flux, and orthogonal stabilizer subspace projections transferring M15 + M26 into AxQM.",
            "tags": ["axqm", "pauli", "clifford", "stabilizer", "commutator", "cohomology", "quantum"],
            "oracle_kind": "axqm_lean4",
            "closure_modules": 32,
        },
        {
            "problem_id": "phys-quasicrystal-hqec-hat-erasure-bridge",
            "domain": "physics",
            "desk": "physlib",
            "title": "Condensed Matter / HQEC: Aperiodic Quasicrystal 4D->2D Holographic Erasure & Z2 Chirality Flux",
            "description": "Bridge M24 Hat monotile 4D->2D cut-and-project lossless bulk-boundary encoding and Z2 chirality flip holonomy to discrete quasicrystal holographic quantum error correction and Z2 plaquette gauge codes.",
            "tags": ["physlib", "holography", "quasicrystal", "hat_monotile", "erasure_recovery", "z2_plaquette"],
            "oracle_kind": "physlib_lean4",
            "closure_modules": 24,
        },
        {
            "problem_id": "physlib-issue-2003-symplectic-canonical-transformations",
            "domain": "physics",
            "desk": "physlib",
            "title": "Hamiltonian Mechanics: Symplectic Canonical Transformations, Liouville Volume & Sp(2,R) ~= SL(2,R)",
            "description": "Formalize nonlinear & linear symplectomorphism invariance of Poisson brackets, Hamilton/Noether flow conservation, Liouville Lebesgue measure preservation, and Sp(2,R) isomorphism in PhyslibAlpha.",
            "tags": ["physlib", "symplectic", "hamiltonian", "liouville", "poisson_bracket", "noether"],
            "oracle_kind": "physlib_lean4",
            "closure_modules": 52,
        },
        {
            "problem_id": "physlib-issue-2406-quantum-battery-locality-bound",
            "domain": "physics",
            "desk": "physlib",
            "title": "Quantum Thermodynamics: k-Local Quantum Battery Charging-Power Bound F(k) = Theta(sqrt(k))",
            "description": "Formalize exact k-local charging-power operator-norm commutator bounds and sharp F(1)=2 witness for qubit quantum batteries in PhyslibAlpha.",
            "tags": ["physlib", "quantum", "commutator", "operator_algebra", "thermodynamics", "locality"],
            "oracle_kind": "physlib_lean4",
            "closure_modules": 44,
        },
        {
            "problem_id": "physlib-issue-1978-local-gauge-jet-iso",
            "domain": "physics",
            "desk": "physlib",
            "title": "Classical Field Theory: LocalGaugeData Taylor Series Jet Group Isomorphism for U(1) and SU(n)",
            "description": "Prove that Taylor series maps smooth local gauge transformations modulo infinite-order contact to the formal gauge-jet group in Physlib.",
            "tags": ["physlib", "gauge_group", "local_gauge", "cohomology", "symmetry", "jet"],
            "oracle_kind": "physlib_lean4",
            "closure_modules": 64,
        },
        # --- Public Math high-CEV real targets (goldbach.tech cross-desk) ---
        {
            "problem_id": "L-goldbach-li-liu-central-positive-obstruction",
            "domain": "math",
            "desk": "goldbach",
            "title": "Goldbach Li-Liu Central Positive Obstruction (Active Lease 106743)",
            "description": "Structural obstruction for Li-Liu symmetric central spectral weight positivity on Goldbach sieve moduli, probing M25 adelic arithmetic + M26 forcing chisel boundaries.",
            "tags": ["goldbach", "li_liu", "obstruction", "sieve", "forcing"],
            "oracle_kind": "goldbach_lean4",
        },
        {
            "problem_id": "L-arxiv-problems-theta-positive",
            "domain": "math",
            "desk": "arxiv-problems",
            "title": "Arxiv 2501.03234 Classical Theta Function Arithmetic Sum Positivity",
            "description": "Positivity of classical theta-function arithmetic sum S(k) via explicit modular/quadratic form inequalities and finite constructive verification, testing M25 ATG arithmetic descent.",
            "tags": ["arxiv", "theta_sum", "modular", "quadratic", "constructive"],
            "oracle_kind": "goldbach_lean4",
            "closure_modules": 96,
        },
        {
            "problem_id": "L-legendre-richert-prime-pairs-through-three-quarters",
            "domain": "math",
            "desk": "legendre",
            "title": "Legendre Richert Prime Pairs Through n^(3/4) Window Bound",
            "description": "Upper bound on Richert prime pairs in square interval [sqrt(n), n^(3/4)] testing prime-pair sieve decomposition and modular library reuse in Lean 4.36.0.",
            "tags": ["legendre", "prime", "sieve", "bound", "number_theory"],
            "oracle_kind": "goldbach_lean4",
        },
        {
            "problem_id": "L-kourovka-finite-group-cohomology-probe",
            "domain": "math",
            "desk": "kourovka",
            "title": "Kourovka Notebook Finite Group Automorphism & Schur-Cohomology Obstruction Probe",
            "description": "Open finite group structure problem probing M13 group representations and M26 Schur commutator flux / local-global lifting obstructions.",
            "tags": ["kourovka", "group", "subgroup", "cohomology", "schur_multiplier", "obstruction"],
            "oracle_kind": "goldbach_lean4",
            "closure_modules": 80,
        },
        {
            "problem_id": "L-quantum-problems-six-dimensional-mub-three",
            "domain": "physics",
            "desk": "quantum-problems",
            "title": "Zauner / 6D Mutually Unbiased Bases (MUB) Dyadic Certificate Compression",
            "description": "d=6=2*3 smallest non-prime-power dimension for mutually unbiased quantum bases; probes dyadic/Fourier interval compression and M15/M24 algebraic number field embeddings.",
            "tags": ["quantum", "mub", "operator_algebra", "hilbert", "certificate"],
            "oracle_kind": "goldbach_lean4",
            "closure_modules": 120,
        },
    ]

    # Also ingest any audited genesis cards so already-known walls are transparently ranked & demoted
    genesis_path = orchestrator_root / "datasets" / "phase0_genesis_cards_v1.json"
    existing_ids = {c["problem_id"] for c in pool}
    if genesis_path.is_file():
        try:
            data = json.loads(genesis_path.read_text(encoding="utf-8"))
            for gc in data.get("genesis_cards", []):
                gid = str(gc.get("problem_id", ""))
                if not gid or gid in existing_ids:
                    continue
                desk = str(gc.get("desk", "unknown"))
                pool.append(
                    {
                        "problem_id": gid,
                        "domain": "physics" if "quantum" in desk else "math",
                        "desk": desk,
                        "title": str(gc.get("title", gid)),
                        "description": f"{gc.get('why_humanity_posed_it', '')} {gc.get('red_team_audit', '')}",
                        "tags": [desk, str(gc.get("obstruction_bridge", "")).lower()],
                        "oracle_kind": "goldbach_lean4",
                        "prior_verdict": str(gc.get("verdict", "")),
                        # Explicitly preserve points as unused metadata to verify 0.0 weight
                        "points": gc.get("score_hint", 0),
                    }
                )
                existing_ids.add(gid)
        except Exception:
            pass

    # Dynamically ingest any live-probed open targets from results/fast_math_target_guidance.json
    guidance_path = orchestrator_root / "results" / "fast_math_target_guidance.json"
    if guidance_path.is_file():
        try:
            gdata = json.loads(guidance_path.read_text(encoding="utf-8"))
            for item in (gdata.get("top_open_cuts") or [])[:12]:
                gid = str(item.get("gap_id", ""))
                if not gid or not item.get("open", False):
                    continue
                # Historical snapshots remain in the research backlog, never in dispatch.
                evidence = {k: item.get(k) for k in (
                    "open", "hard_flag", "reported_users", "missing_local_imports", "imports",
                    "statement", "generated", "finite_decidable", "is_root")}
                evidence["active_claims"] = item.get("active_claims", 0)
                if not 0 <= time.time() - float(gdata.get("observed_unix") or 0) <= 60:
                    evidence["open"] = False
                if gid in existing_ids:
                    next(c for c in pool if c["problem_id"] == gid).update(evidence)
                    continue
                desk = str(item.get("desk", "goldbach"))
                pool.append(
                    {
                        "problem_id": gid,
                        "domain": "physics" if "quantum" in desk else "math",
                        "desk": desk,
                        "title": str(item.get("en") or item.get("zh") or gid)[:140],
                        "description": str(item.get("en") or item.get("zh") or gid),
                        "lean_statement": str(item.get("statement") or "")[:900],
                        **evidence,
                        "tags": [desk, "live_open_cut"],
                        "oracle_kind": "goldbach_lean4",
                        "closure_modules": max(16, 16 * (1 + len(item.get("imports") or []))),
                    }
                )
                existing_ids.add(gid)
        except Exception:
            pass

    return pool


def main() -> int:
    orch_root = Path(__file__).resolve().parents[1]
    ledger_path = orch_root / "datasets" / "problem_contour_ledger_v1.jsonl"
    if not ledger_path.is_file():
        seed_historical_contour_ledger(ledger_path)
    ledger_cards = load_contour_ledger(ledger_path)
    pool = build_dual_domain_candidate_pool(orch_root)
    ranked = capture_and_rank_problems(pool, ledger_cards=ledger_cards)
    out_path = orch_root / "results" / "phase9_cev_priority_queue.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(ranked, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(
        json.dumps(
            {
                "points_weight": ranked["points_weight"],
                "total_candidates": ranked["total_candidates_evaluated"],
                "dispatch_top_5": [
                    {
                        "rank": i + 1,
                        "problem_id": item["problem_id"],
                        "domain": item["domain"],
                        "desk": item["desk"],
                        "cev_score": item["cev_score"],
                        "flagship": item["best_flagship_core"],
                        "wall_reason": item["wall_reason"],
                    }
                    for i, item in enumerate(ranked["dispatch_queue"][:5])
                ],
                "bottom_3_known_walls": [
                    {
                        "problem_id": item["problem_id"],
                        "cev_score": item["cev_score"],
                        "wall_reason": item["wall_reason"],
                    }
                    for item in ranked["ranked_queue"][-3:]
                ],
            },
            indent=2,
            ensure_ascii=False,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
