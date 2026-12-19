"""Phase 9.2 Cognitive-Core Problem-Contour Ledger & Cross-Domain Transfer Compiler (v3.3.0).

Treats EVERY contact with a real mathematical or theoretical physics problem — whether
PROVED, REFUTED, PARTIAL_CONTOUR, or OBSTRUCTED_GAP — as a first-class cognitive asset
that shrinks and redefines the true contour of the problem.

Capabilities:
  1. Hash-chained tamper-evident `datasets/problem_contour_ledger_v1.jsonl` storing
     canonical `ProblemContourCard` entries with 7D structural signatures from
     `das_math_toolkit.structural_morphism_mapper`;
  2. Automatic cross-domain transfer discovery (Math <-> Theoretical Physics, desk A <-> desk B)
     distinguishing constructive proof transfer, counterexample transfer, contour reduction,
     and obstruction-wall early warning;
  3. Automatic `M27+` toolkit expansion blueprint synthesis driven by empirical gap vectors;
  4. Compilation of Success + Failure-Contour + Red-Blue contrast training curricula for
     gap-driven local model expansion (`H-LoRA v5_cognitive_core`).
"""

from __future__ import annotations

import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence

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
    synthesize_expansion_blueprint,
)


VALID_OUTCOMES = frozenset({"PROVED", "REFUTED", "PARTIAL_CONTOUR", "OBSTRUCTED_GAP"})
VALID_OBSTRUCTION_CLASSES = frozenset(
    {
        "NONE",
        "LOGIC_ZFC_WALL",
        "CI_CLOSURE_LIMIT",
        "COMBINATORIAL_EXPLOSION",
        "OPEN_FRONTIER_EQUIVALENCE",
        "NUMERICAL_LOWER_BOUND_WALL",
        "MODEL_TACTIC_GAP",
        "API_OR_THEORY_CUT_MISSING",
    }
)
GENESIS_HASH = "0" * 64


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _canonical_hash(payload: Mapping[str, Any]) -> str:
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def build_problem_contour_card(
    *,
    problem_id: str,
    domain: str,
    desk: str,
    title: str,
    description: str,
    outcome: str,
    obstruction_class: str = "NONE",
    gap_contour_diagnosis: str = "",
    minimal_missing_lemma: str = "",
    reusable_insight: str = "",
    tags: Optional[Sequence[str]] = None,
    lean_statement: str = "",
    evidence_artifact: str = "",
    points_metadata_only: Optional[int] = None,
    recorded_utc: Optional[str] = None,
) -> Dict[str, Any]:
    """Construct a richly annotated ProblemContourCard mapped onto the M01-M26 cognitive core."""
    norm_outcome = outcome.upper().strip()
    if norm_outcome not in VALID_OUTCOMES:
        raise ValueError(f"Invalid outcome {outcome!r}; expected one of {sorted(VALID_OUTCOMES)}")
    norm_obs = obstruction_class.upper().strip()
    if norm_obs not in VALID_OBSTRUCTION_CLASSES:
        raise ValueError(f"Invalid obstruction_class {obstruction_class!r}")

    combined_text = " ".join(
        p for p in (title, description, gap_contour_diagnosis, minimal_missing_lemma, reusable_insight) if p
    )
    mapped = map_problem_to_core_modules(
        problem_id=problem_id,
        description=combined_text,
        tags=tags,
        lean_statement=lean_statement,
        top_k=5,
    )

    return {
        "schema_version": "problem_contour_card_v1",
        "problem_id": str(problem_id),
        "domain": str(domain).lower(),
        "desk": str(desk).lower(),
        "title": str(title),
        "description": str(description),
        "tags": list(tags or ()),
        "lean_statement": str(lean_statement),
        "outcome": norm_outcome,
        "obstruction_class": norm_obs,
        "gap_contour_diagnosis": str(gap_contour_diagnosis),
        "minimal_missing_lemma": str(minimal_missing_lemma),
        "reusable_insight": str(reusable_insight),
        "evidence_artifact": str(evidence_artifact),
        "points_metadata_only": points_metadata_only,
        "signature_vector": mapped["signature"]["vector"],
        "dominant_axis": mapped["signature"]["dominant_axis"],
        "active_axes": mapped["signature"]["active_axes"],
        "core_modules_mapped": [m["module_id"] for m in mapped["top_modules"][:4]],
        "flagship_resonance": mapped["flagship_resonance"],
        "best_flagship_core": mapped["best_flagship_core"],
        "gap_vector": mapped["gap_vector"],
        "gap_magnitude": mapped["gap_magnitude"],
        "uncovered_axes": mapped["uncovered_axes"],
        "recorded_utc": recorded_utc or _utc_now(),
    }


def load_contour_ledger(ledger_path: Path) -> List[Dict[str, Any]]:
    """Read all hash-chained ProblemContourCard entries from a JSONL ledger."""
    if not ledger_path.is_file():
        return []
    entries: List[Dict[str, Any]] = []
    for raw in ledger_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        entries.append(json.loads(line))
    return entries


def append_contour_card(ledger_path: Path, card: Mapping[str, Any], deduplicate: bool = True) -> Dict[str, Any]:
    """Append a ProblemContourCard to the hash-chained JSONL ledger."""
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    existing = load_contour_ledger(ledger_path)

    if deduplicate:
        for prev in existing:
            if (
                prev.get("problem_id") == card.get("problem_id")
                and prev.get("outcome") == card.get("outcome")
                and prev.get("gap_contour_diagnosis") == card.get("gap_contour_diagnosis")
            ):
                return prev

    prev_hash = existing[-1]["entry_hash"] if existing else GENESIS_HASH
    body = {k: v for k, v in card.items() if k not in ("prev_hash", "entry_hash")}
    body["prev_hash"] = prev_hash
    entry_hash = _canonical_hash(body)
    record = {**body, "entry_hash": entry_hash}

    with ledger_path.open("a", encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps(record, ensure_ascii=False, sort_keys=True) + "\n")
    return record


def verify_ledger_integrity(ledger_path: Path) -> Dict[str, Any]:
    """Cryptographically verify the SHA-256 hash chain of the contour ledger."""
    entries = load_contour_ledger(ledger_path)
    expected_prev = GENESIS_HASH
    for idx, rec in enumerate(entries):
        if rec.get("prev_hash") != expected_prev:
            return {
                "valid": False,
                "entries_checked": idx,
                "error": f"Broken prev_hash link at index {idx} ({rec.get('problem_id')})",
            }
        body = {k: v for k, v in rec.items() if k != "entry_hash"}
        recomputed = _canonical_hash(body)
        if rec.get("entry_hash") != recomputed:
            return {
                "valid": False,
                "entries_checked": idx,
                "error": f"Tampered entry_hash at index {idx} ({rec.get('problem_id')})",
            }
        expected_prev = recomputed
    return {
        "valid": True,
        "entries_checked": len(entries),
        "head_hash": expected_prev,
    }


def build_seed_historical_contour_cards() -> List[Dict[str, Any]]:
    """Compile all verified Phase 0-8 real-problem contact records (both successes and failures)."""
    specs: List[Dict[str, Any]] = [
        # --- PROVED: Core Cognitive Tools & Remote Accepted Proofs ---
        dict(
            problem_id="L-goldbach-lx3-function-field-char2",
            domain="math",
            desk="goldbach",
            title="Function-Field Char-2 Polynomial Goldbach / Lx3 Normal Form Proof",
            description="Accepted remote Lean 4.36.0 proof over F_2[X] using Grobner-free modByMonic normal form and Frobenius additivity.",
            outcome="PROVED",
            obstruction_class="NONE",
            gap_contour_diagnosis="Completely proved and accepted on first remote submission via char-2 polynomial normal forms.",
            minimal_missing_lemma="None (closed; generalizable to odd char-p F_q[X]).",
            reusable_insight="Replacing heavy Grobner elimination with explicit monic modByMonic reduction keeps Lean 4 CI replay fast and zero-sorry.",
            tags=["char2", "frobenius", "modByMonic", "goldbach", "remote_accepted"],
            evidence_artifact="das-mathpy-universal-toolkit/das_math_toolkit/grobner_free_normal_form.py",
            points_metadata_only=1352,
        ),
        dict(
            problem_id="M24-hat-monotile-holographic-4d-2d",
            domain="math",
            desk="quasicrystal-holography",
            title="Hat Monotile 4D<->2D Cut-and-Project Bijection, phi^4 Chirality Ratio & Erasure Recovery",
            description="21 literal zero-axiom Lean 4.36.0 theorems formalizing Z[phi] arithmetic, lossless 4D bulk to 2D boundary lifting, Smith-Myers-Kaplan HTPF substitution phi^4 Perron vector, Z2 chirality flip holonomy obstruction, and window erasure recovery.",
            outcome="PROVED",
            obstruction_class="NONE",
            gap_contour_diagnosis="Closed discrete algebraic 4D<->2D holographic isomorphism with literal [] axioms; continuous Spectre Cech deformation remains an external extension frontier.",
            minimal_missing_lemma="Continuous Spectre boundary curve topological conjugacy via 4D deformation family.",
            reusable_insight="Forced chiral flips in aperiodic tilings are the 2D holographic shadow of a Z2 orientation holonomy bundle in 4D internal space, directly isomorphic to quasicrystal HQEC codes.",
            tags=["hat_monotile", "holography", "4d_to_2d", "zphi", "chirality_flip", "zero_axiom"],
            evidence_artifact="das-mathpy-universal-toolkit/lean/M24_HolographicCutProjectMonotile.lean",
        ),
        dict(
            problem_id="M25-atg-adelic-tensor-core",
            domain="math",
            desk="adelic-tensor-geometry",
            title="ATG Core: 0<->inf Projective Duality, Ostrowski Product Balance, Char-2/3 Frobenius & Bareiss",
            description="8 literal zero-axiom Lean 4.36.0 theorems unifying projective site inversion, adelic product conservation, Kronecker tensor rank submultiplicativity, char-2/3 Frobenius additivity, and denominator-free Bareiss companion norms.",
            outcome="PROVED",
            obstruction_class="NONE",
            gap_contour_diagnosis="Closed algebraic/discrete core of ATG; analytic L-function zero-free regions remain outside discrete algebraic envelope.",
            minimal_missing_lemma="Analytic Mellin/explicit-formula bridge linking finite-place Bareiss norms to archimedean zero density.",
            reusable_insight="Denominator-free Bareiss determinants and char-p Frobenius cancellation eliminate rational blowup in Lean 4 arithmetic proofs.",
            tags=["adelic", "ostrowski", "bareiss", "frobenius", "tensor_rank", "zero_axiom"],
            evidence_artifact="das-mathpy-universal-toolkit/lean/M25_ATG_AdelicTensorCore.lean",
        ),
        dict(
            problem_id="M26-cotg-obstruction-forcing-bridge",
            domain="math",
            desk="group-obstruction-forcing",
            title="COTG Bridge: Local Overlap Obstruction, Z2 Holonomy, Schur Flux, Bidirectional Chisel & Farkas",
            description="7 literal zero-axiom Lean 4.36.0 theorems establishing LocalChartCover -> H1/H2 CohomologyFlux -> Bidirectional Forcing Chisel -> Global No-Go / Lorentzian Inertia / Farkas 2-domination lower bounds.",
            outcome="PROVED",
            obstruction_class="NONE",
            gap_contour_diagnosis="Closed finite-group and cyclic Z2 torsor forcing bridge; non-Abelian higher H3 Dijkgraaf-Witten gauge anomalies are ready for Physlib transfer.",
            minimal_missing_lemma="Non-Abelian Lie algebra / Pati-Salam representation anomaly cancellation functor in Mathlib/Physlib.",
            reusable_insight="Gauge-invariant commutator flux in H2 and twisted Z2 holonomy unify finite-group forcing, Mermin contextuality, and lattice Z2 confinement.",
            tags=["cohomology", "schur_multiplier", "holonomy", "forcing_chisel", "farkas", "zero_axiom"],
            evidence_artifact="das-mathpy-universal-toolkit/lean/M26_COTG_ObstructionForcingBridge.lean",
        ),
        dict(
            problem_id="physlib-dual-holdout-transfer-hlora-v4",
            domain="physics",
            desk="physlib",
            title="Dual-Domain Math+Physics H-LoRA v4 Unseen Lean 4 Kernel Generalization (11/12 Physics)",
            description="H-LoRA v4_math_physics improved unseen Lean 4.36.0 physics holdout pass rate from 3/12 to 11/12 (Minkowski boost, lightcone scaling, Z2 plaquette gauge invariance, discrete Stokes, Pauli symplectic antisymmetry, SL2 symplectic det, discrete Noether flux, commutator antisymmetry, Hat golden norm) with 0.0% anchor drop and 0.0 poison rollback delta.",
            outcome="PROVED",
            obstruction_class="NONE",
            gap_contour_diagnosis="Strong positive cross-domain transfer from algebraic/gauge cores to unseen physics holdouts; only Boltzmann microstate product law remained unsolved in physics.",
            minimal_missing_lemma="Multiplicative combinatorial product law induction for Boltzmann microstate counting.",
            reusable_insight="Algebraic/symplectic/gauge symmetries transfer smoothly into local 7B H-LoRA adapters when grounded by zero-hallucination Lean 4 kernel grading.",
            tags=["physlib", "minkowski", "z2_plaquette", "pauli", "symplectic", "noether", "hlora_v4"],
            evidence_artifact="das-self-evolving-orchestrator/results/phase8_dual_math_physics_hlora_v4.json",
        ),
        # --- OBSTRUCTED_GAP & PARTIAL_CONTOUR: Real Boundary-Defining Failures ---
        dict(
            problem_id="L-brownian-buried-points-marked-closure",
            domain="math",
            desk="brownian-buried-points",
            title="Brownian Buried Points Marked Closure (2D SLE6 / Descriptive Set Theory Wall)",
            description="Red-blue Phase-0 audit revealed the frozen target requires Sigma^1_2 measurability / projective determinacy arguments beyond ZFC constructive Lean/Mathlib foundations.",
            outcome="OBSTRUCTED_GAP",
            obstruction_class="LOGIC_ZFC_WALL",
            gap_contour_diagnosis="Exact obstruction isolated: ZFC Sigma^1_2 descriptive set theory independence wall. Continuing direct proof attempts is provably futile without extra set-theoretic axioms.",
            minimal_missing_lemma="Projective determinacy (PD) or Borel reformulation avoiding Sigma^1_2 analytic projection.",
            reusable_insight="Check descriptive set complexity (analytic/coanalytic projections) at Phase-0 before committing compute.",
            tags=["brownian", "zfc", "sigma1_2", "sle", "red_blue_stop"],
            evidence_artifact="das-self-evolving-orchestrator/datasets/phase0_genesis_cards_v1.json",
        ),
        dict(
            problem_id="L-ember-edison-number-theory-buchstab-k2-fine-pure-grh",
            domain="math",
            desk="ember-edison-number-theory",
            title="Buchstab k=2 Fine Pure GRH Sieve (Remote CI Transitive Closure Cap > 1024)",
            description="Transitive Lean module closure exceeds the remote CI verifier hard cap of 1024 modules, causing guaranteed remote rejection/timeout regardless of local proof validity.",
            outcome="OBSTRUCTED_GAP",
            obstruction_class="CI_CLOSURE_LIMIT",
            gap_contour_diagnosis="Exact engineering boundary defined: remote CI closure cap <= 1024 modules. Direct monolithic import graph cannot pass.",
            minimal_missing_lemma="Closure-pruned standalone import cone <= 1024 modules via M20 wavefront DAG decomposition.",
            reusable_insight="Always compute transitive import closure size before writing Lean proof code; encode cap <= 1024 in M23/M26 gate.",
            tags=["sieve", "buchstab", "grh", "ci_closure", "wavefront_dag"],
            evidence_artifact="das-mathpy-universal-toolkit/das_math_toolkit/cotg_obstruction_forcing_bridge.py",
        ),
        dict(
            problem_id="L-mols-ten-s3-target-triple-pair",
            domain="math",
            desk="mols-ten",
            title="Order-10 3-MOLS Z3 Subsquare Exclusion (s3Block56 Triple-Pair)",
            description="Order-10 3-MOLS / OA(5,10) / [5,2,4]_10 MDS code coupled to AME(4,10) quantum entanglement. Rust bitmask Phase-0 sizing proved 4-coordinate OA(4,10) projections exist while 3-axis shadow orbits explode to 1.78e13 (~500 PB).",
            outcome="PARTIAL_CONTOUR",
            obstruction_class="COMBINATORIAL_EXPLOSION",
            gap_contour_diagnosis="Shrank naive brute-force illusion into an exact structural contour: 4-coordinate shadows do NOT vanish; any valid elimination MUST use a genuine 5-coordinate algebraic/spectral/code-weight obstruction.",
            minimal_missing_lemma="5-coordinate MacWilliams / MDS weight-enumerator or orthogonal-array spectral obstruction cutting 1.78e13 shadows.",
            reusable_insight="Fast Phase-0 Rust/exact sizing immediately distinguishes tractable exact-cover certificates from 500 PB explosions and links MOLS(10) directly to AME(4,10) quantum states.",
            tags=["mols", "latin_square", "mds_code", "ame_quantum", "combinatorial_explosion"],
            evidence_artifact="das-self-evolving-orchestrator/datasets/phase0_genesis_cards_v1.json",
            points_metadata_only=2259,
        ),
        dict(
            problem_id="L-quantum-problems-bmv-word-lower",
            domain="physics",
            desk="quantum-problems",
            title="Hagele Refined BMV Complex-Matrix Word Lower Bound",
            description="Tests non-commutative trace positivity for refined exponential words over complex Hermitian PSD matrices. GPU falsifier swept 184,320+ complex-Hermitian Adam trajectories across stiff near-singular spectra.",
            outcome="OBSTRUCTED_GAP",
            obstruction_class="NUMERICAL_LOWER_BOUND_WALL",
            gap_contour_diagnosis="184,320 GPU adversarial trajectories stayed strictly >= 1.00000539 across d=3..6, n,m<=6; refutation contour is empirically closed while analytic proof remains open.",
            minimal_missing_lemma="Non-commutative Lie-Trotter / Stahl-type tracial positivity certificate for complex Hermitian words.",
            reusable_insight="GPU spectral adversarial optimization rapidly separates refutable matrix inequalities from deep operator-algebraic open conjectures.",
            tags=["bmv", "operator_algebra", "trace", "hermitian", "gpu_falsifier"],
            evidence_artifact="das-self-evolving-orchestrator/datasets/phase0_genesis_cards_v1.json",
            points_metadata_only=1650,
        ),
        dict(
            problem_id="L-log-rank-srr-cancel",
            domain="math",
            desk="log-rank",
            title="Log-Rank SRR Cancel & MCG Extension Equivalence Trap",
            description="SrrBridge and McgBridge with protocol-tree Mobius embedding prove 100% logical equivalence to the full open Lovasz-Saks Log-Rank Conjecture.",
            outcome="OBSTRUCTED_GAP",
            obstruction_class="OPEN_FRONTIER_EQUIVALENCE",
            gap_contour_diagnosis="Exact frontier-equivalence trap confirmed: elementary-looking cancellation lemma is logically equivalent to full Log-Rank.",
            minimal_missing_lemma="Resolution of the open Lovasz-Saks Log-Rank Conjecture (super-polylogarithmic rank-vs-communication separation or upper bound).",
            reusable_insight="Inspect bridge/reduction files in the same desk first — an elementary leaf often conceals a 100% equivalence to a famous open conjecture.",
            tags=["log_rank", "communication_complexity", "mobius", "frontier_trap"],
            evidence_artifact="das-self-evolving-orchestrator/datasets/phase0_genesis_cards_v1.json",
            points_metadata_only=732,
        ),
        dict(
            problem_id="L-written-on-the-wall-quartile-two-domination",
            domain="math",
            desk="written-on-the-wall",
            title="Graffiti 389a Quartile 2-Domination Extremal Graph Conjecture",
            description="Extremal graph inequality bounding 2-domination number against quartile degree statistics. M26 Farkas LP certifies exact lower bounds on concrete graphs (C5, P4, Petersen), while general extremal inequality exceeds small-graph counterexample search.",
            outcome="PARTIAL_CONTOUR",
            obstruction_class="API_OR_THEORY_CUT_MISSING",
            gap_contour_diagnosis="Finite-graph Farkas LP duals certify exact gamma_2 bounds, isolating the real gap to an asymptotic/structural discharging or global dual-weight assignment valid for all connected graphs.",
            minimal_missing_lemma="Universal parametric Farkas dual weight function y(v) depending only on local degree/quartile rank.",
            reusable_insight="Concrete LP duals (M04/M26) turn extremal graph conjectures into parametric dual-certificate synthesis problems.",
            tags=["graffiti", "domination", "farkas", "linear_program", "extremal_graph"],
            evidence_artifact="das-mathpy-universal-toolkit/lean/M26_COTG_ObstructionForcingBridge.lean",
        ),
        dict(
            problem_id="L-oeis-a261307",
            domain="math",
            desk="oeis",
            title="OEIS A261307 Rowland-Type Recurrence Primality at Zeros",
            description="Frozen statement: a(n+2)=|a(n+1)-gcd(a(n+1),7(n+1)+6)|; forall n>2, a(n)=0 -> Prime(7n+6). Red-blue verification refuted scout false-positive at n=3,558,575 (7n+6=24,910,031 is PRIME).",
            outcome="PARTIAL_CONTOUR",
            obstruction_class="OPEN_FRONTIER_EQUIVALENCE",
            gap_contour_diagnosis="Eliminated false-positive counterexample and compressed dynamics via exact jump invariant C = m + a(m), verifying first 21 zeros up to m = 1.56e19 with 100% primality.",
            minimal_missing_lemma="Proof that every minimal prime divisor p | (7C+6) lands on a prime zero rather than a composite jump residue.",
            reusable_insight="Rowland-style gcd recurrences admit exact invariant leapfrogging (C = m + a(m)) turning O(10^19) linear scans into millisecond exact verification.",
            tags=["oeis", "prime", "gcd", "recurrence", "invariant", "red_blue_false_positive_caught"],
            evidence_artifact="subagent:1cb83a20-0f64-44e3-90c3-5250662fea5e",
            points_metadata_only=2724,
        ),
        dict(
            problem_id="L-oeis-a166944-goal-main",
            domain="math",
            desk="oeis",
            title="OEIS A166944 Shevelev Twin-Prime Record-Difference Conjecture",
            description="Frozen statement: every record difference R = a(n)-a(n-1) > 5 is the greater prime of a twin prime pair (R-2, R). Red-blue verification refuted false-positive at n=355,725 (both 355,723 and 355,721 are PRIME).",
            outcome="PARTIAL_CONTOUR",
            obstruction_class="OPEN_FRONTIER_EQUIVALENCE",
            gap_contour_diagnosis="Extracted exact invariant D = a(n) - n leapfrogging all 55 record differences up to R = 3.94e17; every record is a twin prime, placing this directly in Shevelev's open conjecture contour.",
            minimal_missing_lemma="Elementary characterization of composite jumps vs twin-prime dominance in D = a(n) - n gcd recurrence.",
            reusable_insight="Invariant leapfrogging D = a(n) - n gives an exact, fast falsification harness and exposes subtle scout indexing errors.",
            tags=["oeis", "twin_prime", "gcd", "recurrence", "invariant", "red_blue_false_positive_caught"],
            evidence_artifact="subagent:1cb83a20-0f64-44e3-90c3-5250662fea5e",
            points_metadata_only=1728,
        ),
        dict(
            problem_id="L-oeis-a002326-conjecture2",
            domain="math",
            desk="oeis",
            title="OEIS A002326 Multiplicative Order of 2 mod p^k Lifting Conjecture (k >= 2)",
            description="Frozen statement: forall k>=2 and odd prime p, ord_{p^{k+1}}(2) = p * ord_{p^k}(2). Red-blue LTE audit proved exact logical equivalence to v_p(2^{p-1}-1) <= 2 for all odd primes p.",
            outcome="OBSTRUCTED_GAP",
            obstruction_class="OPEN_FRONTIER_EQUIVALENCE",
            gap_contour_diagnosis="Sharpest possible contour achieved: by Lifting the Exponent (LTE), the conjecture holds iff NO order-3 super-Wieferich prime (p^3 | 2^{p-1}-1) exists — an open number theory problem checked > 10^17.",
            minimal_missing_lemma="Non-existence (or explicit counterexample > 10^17) of an odd prime p with p^3 | (2^{p-1} - 1).",
            reusable_insight="Checking universal quantifiers with p-adic LTE valuation immediately separates true local checks (p=1093, 3511 have v=2) from open universal number-theoretic walls.",
            tags=["oeis", "padic", "lte", "wieferich", "orderof", "zmod", "open_frontier"],
            evidence_artifact="subagent:1cb83a20-0f64-44e3-90c3-5250662fea5e",
            points_metadata_only=1734,
        ),
        dict(
            problem_id="hlora-v4-red-blue-obstruction-judgment-gap",
            domain="local_model",
            desk="hlora_v4_blind_audit",
            title="Local 7B H-LoRA v4 Red-Blue Verdict Calibration Gap (0/4 Blind Hits)",
            description="In Phase 8.3 blind evaluation, H-LoRA v4 scored 18/24 on constructive Lean proofs (75.0%) but 0/4 on blind Red-Blue Go/Refute/Hard-No-Go obstruction diagnostics.",
            outcome="OBSTRUCTED_GAP",
            obstruction_class="MODEL_TACTIC_GAP",
            gap_contour_diagnosis="Exposed exact cognitive asymmetry: constructive tactic synthesis improved sharply (+41.7%), but adversarial wall recognition (ZFC/CI-closure/frontier-equivalence/false-positive rejection) did not transfer without explicit contrast data.",
            minimal_missing_lemma="Structured Red-Blue decision-boundary corpus pairing frozen statements + closure/LTE/ZFC diagnostics with exact GO/REFUTE/HARD_NO_GO verdicts.",
            reusable_insight="Failure-contour receipts themselves are the exact missing supervision signal needed to train local adversarial discrimination in H-LoRA v5.",
            tags=["red_blue", "hard_no_go", "zfc", "closure", "model_gap", "hlora_v4"],
            evidence_artifact="das-self-evolving-orchestrator/results/phase8_dual_math_physics_hlora_v4.json",
        ),
        dict(
            problem_id="hlora-v4-math-induction-char2-brahmagupta-gap",
            domain="local_model",
            desk="hlora_v4_blind_audit",
            title="Local 7B H-LoRA v4 Constructive Lean 4 Tactic Gaps (Induction, Mod-4/Char-2, Brahmagupta, Boltzmann)",
            description="Exact 6 failing blind holdout items in H-LoRA v4: list_length_append_clean, list_append_nil_clean, nat_parity_square_mod4, char2_frobenius_sum_mod2, brahmagupta_fibonacci_int, and boltzmann_microstate_product_law.",
            outcome="PARTIAL_CONTOUR",
            obstruction_class="MODEL_TACTIC_GAP",
            gap_contour_diagnosis="Failure cluster concentrates on 3 clean constructive proof shapes: (1) structural induction on List/Nat, (2) modular arithmetic / char-2 parity reduction via omega/decide, and (3) multi-variable integer/product ring identities.",
            minimal_missing_lemma="Targeted zero-import Lean 4 induction + modular/char-2 + polynomial-identity contrast pairs in H-LoRA v5.",
            reusable_insight="Auditing individual blind holdout misses pinpoints exact tactic families rather than blindly scaling corpus volume.",
            tags=["induction", "list", "char2", "mod4", "brahmagupta", "boltzmann", "model_gap"],
            evidence_artifact="das-self-evolving-orchestrator/results/phase8_dual_math_physics_hlora_v4.json",
        ),
    ]
    return [build_problem_contour_card(**sp) for sp in specs]


def seed_historical_contour_ledger(ledger_path: Path) -> Dict[str, Any]:
    """Populate the hash-chained contour ledger with all verified historical contact cards."""
    cards = build_seed_historical_contour_cards()
    written = 0
    existing_before = len(load_contour_ledger(ledger_path))
    for card in cards:
        append_contour_card(ledger_path, card, deduplicate=True)
    total_after = len(load_contour_ledger(ledger_path))
    written = total_after - existing_before
    integrity = verify_ledger_integrity(ledger_path)
    return {
        "ledger_path": str(ledger_path),
        "seed_cards_prepared": len(cards),
        "newly_appended": written,
        "total_entries": total_after,
        "integrity": integrity,
    }


def compile_cross_domain_transfer_graph(
    ledger_cards: Sequence[Mapping[str, Any]],
    external_candidates: Optional[Sequence[Mapping[str, Any]]] = None,
    min_similarity: float = 0.48,
) -> List[Dict[str, Any]]:
    """Build cross-domain & cross-desk structural transfer edges from all ledger records."""
    pool: List[Mapping[str, Any]] = list(ledger_cards)
    if external_candidates:
        seen = {str(c.get("problem_id", "")) for c in pool}
        for cand in external_candidates:
            cid = str(cand.get("problem_id", ""))
            if cid and cid not in seen:
                pool.append(cand)
                seen.add(cid)

    edges: List[Dict[str, Any]] = []
    seen_pairs = set()
    for src in ledger_cards:
        hyps = detect_cross_domain_transfers(src, pool, min_similarity=min_similarity, max_results=4)
        for h in hyps:
            key = (h["source_problem_id"], h["target_problem_id"])
            if key not in seen_pairs:
                seen_pairs.add(key)
                edges.append(h)
    edges.sort(key=lambda e: (-e["transfer_score"], e["source_problem_id"], e["target_problem_id"]))
    return edges


def compile_v5_contrast_curriculum_from_ledger(ledger_cards: Sequence[Mapping[str, Any]]) -> List[Dict[str, Any]]:
    """Compile structured Success + Failure-Contour + Red-Blue training pairs for H-LoRA v5."""
    curriculum: List[Dict[str, Any]] = []
    for card in ledger_cards:
        pid = card["problem_id"]
        outcome = card["outcome"]
        obs = card["obstruction_class"]
        if outcome == "OBSTRUCTED_GAP":
            verdict = "HARD_NO_GO"
        elif outcome == "REFUTED":
            verdict = "REFUTE"
        elif outcome == "PROVED":
            verdict = "GO_PROVE"
        else:
            verdict = "NEEDS_DEEPER_THEORY_CUT"

        prompt = (
            f"Red-Blue Structural Contour Audit for [{card['domain']}/{card['desk']}] `{pid}`:\n"
            f"Title: {card['title']}\n"
            f"Description: {card['description']}\n"
            f"Core Modules Mapped: {', '.join(card.get('core_modules_mapped', []))}\n"
            f"Classify exact verdict (GO_PROVE / REFUTE / NEEDS_DEEPER_THEORY_CUT / HARD_NO_GO), "
            f"obstruction class, and minimal missing structural cut."
        )
        completion = (
            f"VERDICT: {verdict}\n"
            f"OBSTRUCTION_CLASS: {obs}\n"
            f"CONTOUR_DIAGNOSIS: {card['gap_contour_diagnosis']}\n"
            f"MINIMAL_MISSING_LEMMA: {card['minimal_missing_lemma']}\n"
            f"REUSABLE_INSIGHT: {card['reusable_insight']}"
        )
        curriculum.append(
            {
                "id": f"contour_rb_{pid}",
                "source_problem_id": pid,
                "domain": card["domain"],
                "outcome": outcome,
                "verdict": verdict,
                "prompt": prompt,
                "completion": completion,
            }
        )
    return curriculum


def generate_cognitive_core_expansion_report(
    ledger_path: Path,
    external_candidates: Optional[Sequence[Mapping[str, Any]]] = None,
) -> Dict[str, Any]:
    """Produce a complete cognitive-core expansion summary, transfer graph, and M27+ blueprint."""
    cards = load_contour_ledger(ledger_path)
    integrity = verify_ledger_integrity(ledger_path)
    blueprint = synthesize_expansion_blueprint(cards)
    transfers = compile_cross_domain_transfer_graph(cards, external_candidates=external_candidates)

    by_outcome: Dict[str, int] = {}
    by_domain: Dict[str, int] = {}
    wall_registry: Dict[str, List[str]] = {}
    for c in cards:
        o = c.get("outcome", "UNKNOWN")
        d = c.get("domain", "unknown")
        by_outcome[o] = by_outcome.get(o, 0) + 1
        by_domain[d] = by_domain.get(d, 0) + 1
        obs = c.get("obstruction_class", "NONE")
        if obs != "NONE":
            wall_registry.setdefault(obs, []).append(c["problem_id"])

    return {
        "schema_version": "cognitive_core_expansion_report_v1",
        "generated_utc": _utc_now(),
        "ledger_integrity": integrity,
        "total_contour_cards": len(cards),
        "outcome_counts": by_outcome,
        "domain_counts": by_domain,
        "diagnosed_wall_registry": wall_registry,
        "cross_domain_transfer_edges_count": len(transfers),
        "top_cross_domain_transfers": transfers[:12],
        "m27_expansion_blueprint": blueprint,
    }


def ingest_external_contour_receipt(
    ledger_path: Path,
    receipt_json_path: Path,
    default_domain: str = "physics",
    evidence_label: Optional[str] = None,
) -> Dict[str, Any]:
    """Ingest external Phase 9.3 Physics or Math contact receipt cards into the hash-chained ledger."""
    raw = json.loads(receipt_json_path.read_text(encoding="utf-8"))
    cards_in = raw.get("contour_cards", [])
    before = len(load_contour_ledger(ledger_path))
    for item in cards_in:
        raw_out = str(item.get("outcome", "PARTIAL_CONTOUR")).upper()
        if raw_out in ("PROVED_LOCAL_READY", "PROVED"):
            outcome = "PROVED"
            obs_default = "NONE"
        elif raw_out in ("REFUTED_LOCAL_READY", "REFUTED"):
            outcome = "REFUTED"
            obs_default = "NONE"
        elif raw_out == "OBSTRUCTED_GAP":
            outcome = "OBSTRUCTED_GAP"
            obs_default = str(item.get("obstruction_class") or "API_OR_THEORY_CUT_MISSING").upper()
        else:
            outcome = "PARTIAL_CONTOUR"
            obs_default = str(item.get("obstruction_class") or "API_OR_THEORY_CUT_MISSING").upper()
        if obs_default not in VALID_OBSTRUCTION_CLASSES:
            obs_default = "API_OR_THEORY_CUT_MISSING"

        raw_dom = str(item.get("domain") or default_domain).lower()
        norm_dom = "physics" if any(k in raw_dom for k in ("phys", "gauge", "relativ", "quantum", "mechanics", "condensed")) else ("math" if raw_dom != "local_model" else "local_model")
        tags = list(item.get("tags") or ())
        for m in item.get("core_modules_mapped") or ():
            if m not in tags:
                tags.append(str(m))
        for t in item.get("transfer_targets") or ():
            tags.append(str(t))

        card = build_problem_contour_card(
            problem_id=str(item.get("problem_id", "unknown")),
            domain=norm_dom,
            desk=str(item.get("desk") or raw_dom).lower(),
            title=str(item.get("title") or item.get("problem_id", "unknown")),
            description=str(item.get("description") or item.get("gap_contour_diagnosis") or item.get("title", "")),
            outcome=outcome,
            obstruction_class=obs_default,
            gap_contour_diagnosis=str(item.get("gap_contour_diagnosis") or ""),
            minimal_missing_lemma=str(item.get("minimal_missing_lemma") or ""),
            reusable_insight=str(item.get("reusable_insight") or ""),
            tags=tags[:16],
            lean_statement=str(item.get("frozen_statement_excerpt") or item.get("lean_statement") or ""),
            evidence_artifact=evidence_label or receipt_json_path.name,
        )
        append_contour_card(ledger_path, card, deduplicate=True)
    after = len(load_contour_ledger(ledger_path))
    return {
        "source_receipt": receipt_json_path.name,
        "cards_processed": len(cards_in),
        "newly_appended": after - before,
        "total_entries": after,
        "integrity": verify_ledger_integrity(ledger_path),
    }


def main() -> int:
    orch_root = Path(__file__).resolve().parents[1]
    ledger_path = orch_root / "datasets" / "problem_contour_ledger_v1.jsonl"
    seed_res = seed_historical_contour_ledger(ledger_path)
    report = generate_cognitive_core_expansion_report(ledger_path)
    out_path = orch_root / "results" / "phase9_cognitive_core_expansion_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"seed": seed_res, "blueprint": report["m27_expansion_blueprint"]}, indent=2, ensure_ascii=False))
    return 0 if report["ledger_integrity"]["valid"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
