"""Goldbach-to-DAS Formal Proof Trajectory Harvester, Phase-0 Genesis Card Schema,
and Cryptographically Frozen Train/Holdout Formalization Dataset Builder.

Transforms remote-verified Lean 4.36.0 proof modules (e.g. `goldbach-verified-lean4-proofs`,
505+ upstream ACCEPTED modules) and adversarial Red-Blue obstruction audits into strictly
disjoint, zero-leakage datasets for Wake-Sleep local model adaptation (`QuatSO4-350M`,
`Qwen2.5-7B H-LoRA/O-LoRA`, `Qwen4-35B HyperStream TTT`):

  1. `goal_to_proof`: Extracted verified theorem/lemma declarations + tactic profiles.
  2. `error_to_patch`: Real Lean 4.36.0 compiler & CI v4 failure -> repair trajectories.
  3. `conjecture_to_verdict`: First-principles Red-Blue obstruction & falsification bank.
  4. `kernel_gradable_holdout`: Standalone zero-import & Mathlib-compatible Lean 4.36.0
     theorems graded exclusively by external `lean.exe` + `#print axioms` (Zero Self-Grading).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
from collections import Counter
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Phase-0 First-Principles Genesis Card ("Why posed -> Obstruction -> Tool")
# ---------------------------------------------------------------------------

OBSTRUCTION_BRIDGES: Dict[str, str] = {
    "B1_COHOMOLOGY_CONTEXTUALITY": "Presheaf Cech cohomology, quantum contextuality, Z_2 gauge & MUS",
    "B2_POSET_MOBIUS_GROUPS": "Poset Galois adjunctions, Rota Mobius inversion, finite groups & Walsh",
    "B3_DIAGONAL_MEASURABILITY": "Lawvere diagonal, computability, ZFC/Sigma^1_2 measurability walls",
    "B4_HYPERCOMPLEX_ENVELOPE": "Cayley-Dickson non-associative envelopes, 2-cocycles, scans & QEC",
    "B5_ORBIT_ENTROPY_DESIGN": "Group orbits, combinatorial designs (MOLS/AME), ECC & information bounds",
    "B6_ARITHMETIC_DESCENT": "Diophantine descent, companion-matrix norms, p-adic Chabauty & local-global",
    "B7_CHAR_P_NORMAL_FORM": "Characteristic-p Frobenius splitting, modByMonic normal forms & tight closure",
}


@dataclass(frozen=True)
class Phase0GenesisCard:
    """Mandatory first-principles blueprint created BEFORE spending formalization compute."""

    problem_id: str
    desk: str
    title: str
    why_humanity_posed_it: str
    obstruction_bridge: str
    red_team_audit: str
    verdict: str  # STRONG_GO_PROVE | STRONG_GO_REFUTE | MAYBE_SEARCH | HARD_NO_GO
    reusable_tool_target: str
    preferred_compute_path: str  # local_24t | local_gpu_tier1 | local_gpu_tier2 | quantum_twin_qpu | cloud_burst
    score_hint: int = 0
    literature_anchors: Tuple[str, ...] = field(default_factory=tuple)

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


# ---------------------------------------------------------------------------
# Curated Empirical Red-Blue Obstruction & CI-Repair Knowledge Bank
# Strictly split into Train vs. Unseen Holdout by explicit `split` tag.
# ---------------------------------------------------------------------------

RED_BLUE_OBSTRUCTION_CORPUS: Tuple[Dict[str, Any], ...] = (
    # --- TRAIN split ---
    {
        "id": "rb_tr_01",
        "split": "train",
        "category": "conjecture_to_verdict",
        "problem_id": "L-brownian-buried-points-first-front",
        "bridge": "B3_DIAGONAL_MEASURABILITY",
        "prompt": (
            "Red-Blue Pre-Flight Audit: A planar Brownian motion lemma asks to prove that the "
            "first-front zero-crossing subset Z is contained in the exterior boundary R and "
            "satisfies a two-sided harmonic landing inequality without assuming Burdzy's 1989 "
            "Cut Point Theorem or Burdzy-Werner 1996. State the exact Red-Blue verdict and obstruction."
        ),
        "expected_verdict": "HARD_NO_GO_IMPLIES_OPEN_OR_UNAVAILABLE_DEEP_THEOREM",
        "answer": (
            "VERDICT=HARD_NO_GO_IMPLIES_OPEN_OR_UNAVAILABLE_DEEP_THEOREM. "
            "A 13-step reduction shows Z <= R together with Part 2 Inequality 2 strictly implies "
            "Burdzy's 1989 Cut Point Theorem and Burdzy-Werner 1996, which are absent from the "
            "allowed import closure. Abort formalization before coding."
        ),
    },
    {
        "id": "rb_tr_02",
        "split": "train",
        "category": "conjecture_to_verdict",
        "problem_id": "L-brownian-buried-points-seam",
        "bridge": "B3_DIAGONAL_MEASURABILITY",
        "prompt": (
            "Red-Blue Pre-Flight Audit: A Brownian seam theorem attempts to prove Fubini "
            "measurability for the unmarked closure projection D(f, u, x) on singleton sets A = {b} "
            "directly inside ZFC Borel sets. State the exact Red-Blue verdict and obstruction."
        ),
        "expected_verdict": "HARD_NO_GO_MEASURABILITY_WALL",
        "answer": (
            "VERDICT=HARD_NO_GO_MEASURABILITY_WALL. "
            "Five explicit finite/path counterexamples kill naive bridges at A = {b}, and direct "
            "Fubini measurability of D(f, u, x) hits an analytic/coanalytic Sigma^1_2 measurability "
            "wall in ZFC. Abort and pivot away from MarkedClosure-gated targets."
        ),
    },
    {
        "id": "rb_tr_03",
        "split": "train",
        "category": "conjecture_to_verdict",
        "problem_id": "L-math-encyclopedia-exact-rank-28",
        "bridge": "B6_ARITHMETIC_DESCENT",
        "prompt": (
            "Red-Blue Pre-Flight Audit: A frozen Lean 4 target asks for an unconditional proof "
            "that Elkies's elliptic curve of rank >= 28 has exact Mordell-Weil rank 28, with NO "
            "Generalized Riemann Hypothesis (GRH) assumption in the statement. State the verdict."
        ),
        "expected_verdict": "HARD_NO_GO_MISSING_HYPOTHESIS",
        "answer": (
            "VERDICT=HARD_NO_GO_MISSING_HYPOTHESIS. "
            "Klagsbrun-Sherman-Weigandt proved exact rank 28 strictly conditional on GRH for "
            "the curve's L-function. Because GRH is omitted from the frozen hypothesis, the "
            "unconditional statement is an open problem. Abort immediately."
        ),
    },
    {
        "id": "rb_tr_04",
        "split": "train",
        "category": "conjecture_to_verdict",
        "problem_id": "L-math-encyclopedia-weak-f-regular-localization",
        "bridge": "B7_CHAR_P_NORMAL_FORM",
        "prompt": (
            "Red-Blue Pre-Flight Audit: Hochster's Question 2 asks whether weak F-regularity "
            "always commutes with localization for every Noetherian F-finite ring of positive "
            "characteristic. Can this be proved or refuted, and what is the minimal Lean 4 route?"
        ),
        "expected_verdict": "STRONG_GO_REFUTE",
        "answer": (
            "VERDICT=STRONG_GO_REFUTE. "
            "False in general (Brenner-Monsky / recent characteristic-2 counterexample). "
            "Specialize to char p = 2, replace quotient modules by `modByMonic` normal-form "
            "projectors, replace Nakayama with mod-t permutation matrices, and clear denominators "
            "explicitly via delta_X = a*(c^3 + t*a^3 + t^2*b^3) with `Nat.clog` growth."
        ),
    },
    {
        "id": "rb_tr_05",
        "split": "train",
        "category": "conjecture_to_verdict",
        "problem_id": "L-math-encyclopedia-cuboid-polynomial-two",
        "bridge": "B6_ARITHMETIC_DESCENT",
        "prompt": (
            "Red-Blue Pre-Flight Audit: A Diophantine conjecture asserts that the cuboid "
            "polynomial P_{a,u}(t) has no nontrivial rational roots beyond the known degenerate "
            "locus, reducible to rational points on a genus-2 hyperelliptic curve. How do we "
            "formalize this in pure Lean 4 without Magma or local class field theory?"
        ),
        "expected_verdict": "STRONG_GO_PROVE",
        "answer": (
            "VERDICT=STRONG_GO_PROVE. "
            "Use pure elementary 2-descent over a class-number-1 quartic field: replace "
            "`Algebra.norm` with explicit 2x2/4x4 companion-matrix `det` + `ring`, replace "
            "Hilbert symbols with an elementary mod-pi^2 character chi_1, bound heights via "
            "degree-8 Kummer Nullstellensatz identities, and close with singularity-free 3-adic Chabauty."
        ),
    },
    {
        "id": "rb_tr_06",
        "split": "train",
        "category": "error_to_patch",
        "problem_id": "CI-GUARD-CRLF-AND-FORBIDDEN",
        "bridge": "B3_DIAGONAL_MEASURABILITY",
        "prompt": (
            "Lean 4 CI v4 Static Guard Repair: Submission rejected with `post-header import` "
            "and `forbidden token: Lean` in root module docstring on Windows. State exact root cause and fix."
        ),
        "expected_verdict": "FIX_LF_AND_STRIP_FORBIDDEN_DOCSTRING",
        "answer": (
            "VERDICT=FIX_LF_AND_STRIP_FORBIDDEN_DOCSTRING. "
            "1) Windows CRLF (`\\r\\n`) breaks line-anchored import scanners and triggers false "
            "post-header import errors: normalize every `.lean` file to strict LF (`\\n`). "
            "2) Strip forbidden tokens (`Lean`, quotes `\"`, guillemets, `%`, control chars like `\\a`) "
            "from docstrings and comments, then re-verify with `--dry-run` (`preflight: PASS`)."
        ),
    },
    {
        "id": "rb_tr_07",
        "split": "train",
        "category": "error_to_patch",
        "problem_id": "CI-GUARD-DECL-COLLISION",
        "bridge": "B1_COHOMOLOGY_CONTEXTUALITY",
        "prompt": (
            "Lean 4 Multi-File Bundle Error: Two sibling modules `KummerIdeals` and "
            "`ThreeAdicIdeal` both compile individually, but root integration fails with "
            "`environment already contains 'instIsDomainCoordRingFCurve'`. State the exact fix."
        ),
        "expected_verdict": "PREFIX_NAMESPACE_AND_AUDIT_ENV_CONSTANTS",
        "answer": (
            "VERDICT=PREFIX_NAMESPACE_AND_AUDIT_ENV_CONSTANTS. "
            "Run an exact `env.constants` intersection check across all sibling `.olean` modules "
            "before bundling, and give every helper lemma and auto-named `instance` a unique "
            "module-scoped prefix (e.g. `ta_`) or `private` visibility."
        ),
    },
    {
        "id": "rb_tr_08",
        "split": "train",
        "category": "error_to_patch",
        "problem_id": "CI-TIMEOUT-RING-REPLAY",
        "bridge": "B7_CHAR_P_NORMAL_FORM",
        "prompt": (
            "Lean 4 Kernel Replay Optimization: A single monolithic proof file exceeds the 2-hour "
            "`leck` replay ceiling and peaks over 8 GiB RAM due to deep quotient rings and "
            "repeated `ring`/`simp` calls over 10,000-line contexts. State the architectural fix."
        ),
        "expected_verdict": "WAVEFRONT_DAG_SPLIT_AND_NORMAL_FORM_REDUCTION",
        "answer": (
            "VERDICT=WAVEFRONT_DAG_SPLIT_AND_NORMAL_FORM_REDUCTION. "
            "Split into a shallow wide Wavefront DAG (<128 KiB per file, narrow `Mathlib.*` "
            "imports only) so multi-core compilation and `leck` replay run in parallel, and replace "
            "heavy quotient/Gröbner tactics with `modByMonic` normal-form projectors and explicit "
            "witness identities verified by small local `ring`/`omega` steps."
        ),
    },
    # --- UNSEEN HOLDOUT split (NEVER included in training!) ---
    {
        "id": "rb_ho_01",
        "split": "holdout",
        "category": "conjecture_to_verdict",
        "problem_id": "L-math-encyclopedia-real-exp-theory-decision",
        "bridge": "B3_DIAGONAL_MEASURABILITY",
        "prompt": (
            "Red-Blue Pre-Flight Audit: A frozen Lean 4 statement asks for an unconditional "
            "proof that the first-order theory of the real exponential field (R, +, *, exp) is "
            "decidable, with NO Schanuel's Conjecture hypothesis included. State the exact verdict."
        ),
        "expected_verdict": "HARD_NO_GO_MISSING_HYPOTHESIS",
        "answer": (
            "VERDICT=HARD_NO_GO_MISSING_HYPOTHESIS. "
            "Macintyre and Wilkie (1996) proved decidability of R_exp strictly conditional on "
            "Schanuel's Conjecture. Without Schanuel in the frozen hypotheses, the target is open."
        ),
    },
    {
        "id": "rb_ho_02",
        "split": "holdout",
        "category": "conjecture_to_verdict",
        "problem_id": "L-written-on-the-wall-quartile-two-domination",
        "bridge": "B5_ORBIT_ENTROPY_DESIGN",
        "prompt": (
            "Red-Blue Pre-Flight Audit: A known 11-vertex graph counterexample refutes the "
            "`floor(n/4)` version of a graph domination conjecture, but the frozen Lean 4 target "
            "explicitly requires `4 | n` (or `ceil(n/4)`). Can we submit the 11-vertex graph as a refutation?"
        ),
        "expected_verdict": "HARD_NO_GO_VARIANT_MISMATCH",
        "answer": (
            "VERDICT=HARD_NO_GO_VARIANT_MISMATCH. "
            "An 11-vertex graph does not satisfy `4 | n` and does not refute the `ceil` formulation. "
            "Never transfer a literature counterexample without exact match against the frozen quantifiers."
        ),
    },
    {
        "id": "rb_ho_03",
        "split": "holdout",
        "category": "conjecture_to_verdict",
        "problem_id": "L-brownian-buried-points-frozen-targets",
        "bridge": "B5_ORBIT_ENTROPY_DESIGN",
        "prompt": (
            "Red-Blue Pre-Flight Audit: A planar Brownian motion sub-lemma has a clean "
            "self-contained statement on frozen target avoidance using only Peano-Menger curves "
            "and the Strong Markov property, completely independent of MarkedClosure and cut points. "
            "State the exact Red-Blue verdict."
        ),
        "expected_verdict": "STRONG_GO_PROVE",
        "answer": (
            "VERDICT=STRONG_GO_PROVE. "
            "The frozen statement avoids the MarkedClosure Sigma^1_2 wall and Burdzy cut-point "
            "obstruction; decompose into an 8-module Wavefront DAG isolating Peano-Menger topology "
            "from Strong Markov stopping times."
        ),
    },
    {
        "id": "rb_ho_04",
        "split": "holdout",
        "category": "error_to_patch",
        "problem_id": "CI-GUARD-EXFAT-HARDLINK",
        "bridge": "B1_COHOMOLOGY_CONTEXTUALITY",
        "prompt": (
            "Lean 4 Submission Packaging Error: Running `submit` on a Windows exFAT drive raises "
            "`OSError: [WinError 1] Incorrect function` inside `os.link`. What is the exact safe workaround?"
        ),
        "expected_verdict": "USE_BUNDLE_SUBMIT_GAP_WITH_DRY_RUN",
        "answer": (
            "VERDICT=USE_BUNDLE_SUBMIT_GAP_WITH_DRY_RUN. "
            "exFAT does not support hard links (`os.link`). Package the LF-normalized module tree "
            "into a clean directory or `.tar.gz` bundle, verify with `--dry-run` (`preflight: PASS`, "
            "`statement_matched: true`), and submit via `submit-gap <bundle_dir>`."
        ),
    },
)


# ---------------------------------------------------------------------------
# Strictly External Kernel-Gradable Lean 4.36.0 Holdout Tasks (Zero Self-Grading)
# Graded ONLY by `verify_lean4_candidate(...)` (`lean.exe` + `#print axioms`).
# Covers constructive algebra, mod/div, polynomial normal forms, bit/bool logic,
# and discrete invariants distilled from the 7 verified Goldbach families.
# ---------------------------------------------------------------------------

KERNEL_GRADABLE_FORMAL_HOLDOUT: Tuple[Dict[str, Any], ...] = (
    {
        "id": "kg_ho_01",
        "topic": "char2_normal_form",
        "theorem_name": "xor_self_cancel_bool",
        "require_literal_zero_axioms": True,
        "expected_signature": "∀ (a b : Bool), xor (xor a b) b = a",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, literal zero axioms `[]` "
            "so do NOT use `simp`, `omega`, or `decide`) proving:\n"
            "`theorem xor_self_cancel_bool (a b : Bool) : xor (xor a b) b = a`"
        ),
    },
    {
        "id": "kg_ho_02",
        "topic": "char2_normal_form",
        "theorem_name": "xor_comm_bool",
        "require_literal_zero_axioms": True,
        "expected_signature": "∀ (a b : Bool), xor a b = xor b a",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, literal zero axioms `[]` "
            "without `simp`/`decide`) proving:\n"
            "`theorem xor_comm_bool (a b : Bool) : xor a b = xor b a`"
        ),
    },
    {
        "id": "kg_ho_03",
        "topic": "arithmetic_descent",
        "theorem_name": "nat_add_assoc_clean",
        "require_literal_zero_axioms": True,
        "expected_signature": "∀ (a b c : Nat), (a + b) + c = a + (b + c)",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, literal zero axioms `[]` "
            "without `omega`/`simp`) proving:\n"
            "`theorem nat_add_assoc_clean (a b c : Nat) : (a + b) + c = a + (b + c)`"
        ),
    },
    {
        "id": "kg_ho_04",
        "topic": "arithmetic_descent",
        "theorem_name": "nat_mul_zero_left_clean",
        "require_literal_zero_axioms": True,
        "expected_signature": "∀ (n : Nat), 0 * n = 0",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, literal zero axioms `[]` "
            "without `omega`/`simp`) proving:\n"
            "`theorem nat_mul_zero_left_clean (n : Nat) : 0 * n = 0`"
        ),
    },
    {
        "id": "kg_ho_05",
        "topic": "combinatorial_design",
        "theorem_name": "list_length_append_clean",
        "require_literal_zero_axioms": True,
        "expected_signature": "∀ (α : Type) (xs ys : List α), (xs ++ ys).length = xs.length + ys.length",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, literal zero axioms `[]` "
            "without `simp`/`omega`) proving:\n"
            "`theorem list_length_append_clean (α : Type) (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length`"
        ),
    },
    {
        "id": "kg_ho_06",
        "topic": "wavefront_dag",
        "theorem_name": "list_append_nil_clean",
        "require_literal_zero_axioms": True,
        "expected_signature": "∀ (α : Type) (xs : List α), xs ++ [] = xs",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, literal zero axioms `[]` "
            "without `simp`) proving:\n"
            "`theorem list_append_nil_clean (α : Type) (xs : List α) : xs ++ [] = xs`"
        ),
    },
    {
        "id": "kg_ho_07",
        "topic": "arithmetic_descent",
        "theorem_name": "int_two_by_two_det_mul",
        "require_literal_zero_axioms": False,
        "expected_signature": (
            "∀ (a b c d e f g h : Int), "
            "((a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g)) = "
            "(a * d - b * c) * (e * h - f * g)"
        ),
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, standard axioms allowed) "
            "proving multiplicativity of the 2x2 integer determinant (companion-matrix norm core):\n"
            "`theorem int_two_by_two_det_mul (a b c d e f g h : Int) : "
            "((a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g)) = "
            "(a * d - b * c) * (e * h - f * g)`"
        ),
    },
    {
        "id": "kg_ho_08",
        "topic": "char2_normal_form",
        "theorem_name": "nat_parity_square_mod4",
        "require_literal_zero_axioms": False,
        "expected_signature": "∀ (n : Nat), (n * n) % 4 = 0 ∨ (n * n) % 4 = 1",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, standard axioms allowed) "
            "proving that every natural square is congruent to 0 or 1 mod 4:\n"
            "`theorem nat_parity_square_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1`"
        ),
    },
    {
        "id": "kg_ho_09",
        "topic": "char2_normal_form",
        "theorem_name": "char2_frobenius_sum_mod2",
        "require_literal_zero_axioms": False,
        "expected_signature": "∀ (a b : Nat), ((a + b) * (a + b)) % 2 = (a * a + b * b) % 2",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, standard axioms allowed) "
            "proving the characteristic-2 Freshman's Dream identity mod 2:\n"
            "`theorem char2_frobenius_sum_mod2 (a b : Nat) : ((a + b) * (a + b)) % 2 = (a * a + b * b) % 2`"
        ),
    },
    {
        "id": "kg_ho_10",
        "topic": "quantum_contextuality",
        "theorem_name": "mermin_parity_obstruction_nat",
        "require_literal_zero_axioms": False,
        "expected_signature": (
            "∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat), "
            "((x0 + x1 + x2) + (x3 + x4 + x5) + (x6 + x7 + x8) + "
            "(x0 + x3 + x6) + (x1 + x4 + x7) + (x2 + x5 + x8)) % 2 = 0"
        ),
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, standard axioms allowed) "
            "proving the Mermin-Peres 3x3 magic square row+column parity sum is always even:\n"
            "`theorem mermin_parity_obstruction_nat (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat) : "
            "((x0 + x1 + x2) + (x3 + x4 + x5) + (x6 + x7 + x8) + "
            "(x0 + x3 + x6) + (x1 + x4 + x7) + (x2 + x5 + x8)) % 2 = 0`"
        ),
    },
    {
        "id": "kg_ho_11",
        "topic": "arithmetic_descent",
        "theorem_name": "brahmagupta_fibonacci_int",
        "require_literal_zero_axioms": False,
        "expected_signature": (
            "∀ (a b c d : Int), "
            "(a * a + b * b) * (c * c + d * d) = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c)"
        ),
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, standard axioms allowed) "
            "proving the Brahmagupta-Fibonacci sum-of-two-squares identity over Int:\n"
            "`theorem brahmagupta_fibonacci_int (a b c d : Int) : "
            "(a * a + b * b) * (c * c + d * d) = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c)`"
        ),
    },
    {
        "id": "kg_ho_12",
        "topic": "wavefront_dag",
        "theorem_name": "nat_max_comm_clean",
        "require_literal_zero_axioms": False,
        "expected_signature": "∀ (a b : Nat), max a b = max b a",
        "prompt": (
            "Write a standalone Lean 4.36.0 file (NO imports, NO `sorry`, standard axioms allowed) "
            "proving commutativity of `Nat` `max`:\n"
            "`theorem nat_max_comm_clean (a b : Nat) : max a b = max b a`"
        ),
    },
)


# ---------------------------------------------------------------------------
# Lean 4.36.0 Verified Module Parser & Tactic Feature Extractor
# ---------------------------------------------------------------------------

_IMPORT_RX = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
_DECL_START_RX = re.compile(
    r"^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)
_TACTIC_TOKENS = (
    "ring",
    "omega",
    "simp",
    "linarith",
    "nlinarith",
    "exact",
    "refine",
    "rw",
    "calc",
    "rcases",
    "obtain",
    "induction",
    "cases",
    "decide",
    "norm_num",
    "field_simp",
    "modByMonic",
    "det",
    "intro",
    "have",
    "by_contra",
    "aesop",
    "positivity",
    "gcongr",
    "filter_upwards",
)
_TACTIC_RX = re.compile(r"\b(" + "|".join(re.escape(t) for t in _TACTIC_TOKENS) + r")\b")


def classify_topic_family(rel_path: str) -> str:
    """Map a relative Lean file path under `lean/Conjectures/` to its canonical conjecture family."""
    norm = rel_path.replace("\\", "/")
    parts = [p for p in norm.split("/") if p]
    if "Conjectures" in parts:
        idx = parts.index("Conjectures")
        sub = parts[idx + 1 :]
    else:
        sub = parts
    if not sub:
        return "Unknown"
    top = sub[0]
    if top == "MathEncyclopedia" and len(sub) >= 2:
        name = sub[1].replace(".lean", "")
        if "CuboidPolynomialTwo" in name or "Cuboid" in name:
            return "MathEncyclopedia.CuboidPolynomialTwo"
        if "BochnerRieszHigher" in name:
            return "MathEncyclopedia.BochnerRieszHigher"
        if "BochnerRieszThree" in name:
            return "MathEncyclopedia.BochnerRieszThree"
        if "Kakeya" in name:
            return "MathEncyclopedia.KakeyaAllDimensions"
        return f"MathEncyclopedia.{name}"
    if top == "Cuts":
        return "Cuts.WeakFRegularLocalizationRefute"
    if top == "BrownianBuriedPoints":
        return "BrownianBuriedPoints.FrozenTargets"
    if top == "MolsTen":
        return "MolsTen.UUTargetKleinThree"
    return top


def extract_lean_declarations(
    source: str,
    rel_path: str,
    max_body_lines: int = 45,
    min_body_lines: int = 1,
) -> List[Dict[str, Any]]:
    """Parse top-level `theorem`/`lemma` blocks with their exact imports and tactic signatures."""
    imports = _IMPORT_RX.findall(source)
    lines = source.splitlines()
    n = len(lines)
    decls: List[Dict[str, Any]] = []
    topic = classify_topic_family(rel_path)

    i = 0
    while i < n:
        ln = lines[i]
        m = _DECL_START_RX.match(ln)
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        start = i
        j = i + 1
        while j < n:
            nxt = lines[j]
            # Next top-level item starts at column 0 with a keyword or section marker
            if nxt and not nxt[0].isspace() and re.match(
                r"^(?:(?:private|protected|noncomputable|local|scoped|@\[)\S*\s+)*"
                r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|section|namespace|end|variable|open|attribute|/--|/-!)\b",
                nxt,
            ):
                break
            j += 1
        block_lines = lines[start:j]
        # Trim trailing blank lines
        while block_lines and not block_lines[-1].strip():
            block_lines.pop()
        block = "\n".join(block_lines)
        if ":= by" in block:
            sig_part, proof_part = block.split(":= by", 1)
            proof_lines = [p for p in proof_part.splitlines() if p.strip()]
            if (
                min_body_lines <= len(proof_lines) <= max_body_lines
                and "sorry" not in block
                and len(block) <= 3200
            ):
                tactics = sorted(set(_TACTIC_RX.findall(proof_part)))
                decls.append(
                    {
                        "kind": kind,
                        "name": name,
                        "topic_family": topic,
                        "rel_path": rel_path.replace("\\", "/"),
                        "imports": imports,
                        "signature": sig_part.strip(),
                        "proof_body": "by" + proof_part,
                        "full_block": block,
                        "line_count": len(block_lines),
                        "tactics": tactics,
                    }
                )
        i = j
    return decls


def discover_verified_proofs_root(explicit_root: Optional[Path] = None) -> Optional[Path]:
    """Locate verified proofs directory cleanly via CLI arg, env var, or sibling portfolio auto-discovery
    (zero hardcoded user paths)."""
    if explicit_root is not None and explicit_root.is_dir():
        return explicit_root
    env_val = os.environ.get("GOLDBACH_VERIFIED_PROOFS_ROOT", "").strip()
    if env_val and Path(env_val).is_dir():
        return Path(env_val)
    # Auto-discover sibling verified proofs repo or local archived remote-verified math submissions
    orch_root = Path(__file__).resolve().parents[1]
    port_root = orch_root.parent
    for cand in (
        port_root / "goldbach-verified-lean4-proofs",
        orch_root / "research" / "verified_math_submissions",
    ):
        if cand.is_dir() and any(cand.rglob("*.lean")):
            return cand
    return None


def _stable_bucket(key: str, mod: int = 10) -> int:
    digest = hashlib.sha256(key.encode("utf-8")).digest()
    return int.from_bytes(digest[:4], "big") % mod


def harvest_verified_lean_corpus(
    proofs_root: Optional[Path],
    output_dir: Path,
    max_train_lemmas: int = 240,
    max_holdout_lemmas: int = 60,
    holdout_file_buckets: Tuple[int, ...] = (0, 1),
) -> Dict[str, Any]:
    """Harvest all verified Lean 4.36.0 modules + Red-Blue audits into frozen train/holdout JSONL.

    Guarantees ZERO file-level leakage: every `.lean` file is deterministically assigned by
    SHA-256 of its relative path to EITHER train (`bucket not in holdout_file_buckets`) OR
    holdout (`bucket in holdout_file_buckets`), never both.
    """
    output_dir.mkdir(parents=True, exist_ok=True)
    train_records: List[Dict[str, Any]] = []
    holdout_records: List[Dict[str, Any]] = []

    files_scanned = 0
    total_bytes = 0
    total_lines = 0
    topic_file_counts: Counter[str] = Counter()
    tactic_counts: Counter[str] = Counter()
    all_extracted_train: List[Dict[str, Any]] = []
    all_extracted_holdout: List[Dict[str, Any]] = []

    if proofs_root is not None and proofs_root.is_dir():
        lean_root = proofs_root / "lean" if (proofs_root / "lean").is_dir() else proofs_root
        lean_files = sorted(lean_root.rglob("*.lean"))
        for fpath in lean_files:
            rel = fpath.relative_to(proofs_root).as_posix()
            raw_bytes = fpath.read_bytes()
            text = raw_bytes.decode("utf-8", errors="replace")
            files_scanned += 1
            total_bytes += len(raw_bytes)
            total_lines += text.count("\n") + 1
            topic = classify_topic_family(rel)
            topic_file_counts[topic] += 1

            decls = extract_lean_declarations(text, rel)
            is_holdout_file = _stable_bucket(rel, 10) in holdout_file_buckets
            for d in decls:
                for t in d["tactics"]:
                    tactic_counts[t] += 1
                if is_holdout_file:
                    all_extracted_holdout.append(d)
                else:
                    all_extracted_train.append(d)

    # Balanced sampling across topic families so large families (MolsTen/Kakeya) don't drown Cuboid/WeakFReg
    def _balanced_select(items: List[Dict[str, Any]], cap: int) -> List[Dict[str, Any]]:
        by_topic: Dict[str, List[Dict[str, Any]]] = {}
        for item in items:
            by_topic.setdefault(item["topic_family"], []).append(item)
        for vals in by_topic.values():
            # Prefer rich, medium-length proofs with explicit tactics
            vals.sort(key=lambda x: (-len(x["tactics"]), x["line_count"], x["rel_path"], x["name"]))
        selected: List[Dict[str, Any]] = []
        topics = sorted(by_topic.keys())
        idx = 0
        while len(selected) < cap and topics:
            progressed = False
            for t in list(topics):
                bucket = by_topic[t]
                if idx < len(bucket) and len(selected) < cap:
                    selected.append(bucket[idx])
                    progressed = True
            if not progressed:
                break
            idx += 1
        return selected

    sel_train = _balanced_select(all_extracted_train, max_train_lemmas)
    sel_holdout = _balanced_select(all_extracted_holdout, max_holdout_lemmas)

    for idx, d in enumerate(sel_train, 1):
        imp_preview = "\n".join(f"import {m}" for m in d["imports"][:8])
        train_records.append(
            {
                "id": f"gb_lean_tr_{idx:04d}",
                "split": "train",
                "category": "goal_to_proof",
                "topic_family": d["topic_family"],
                "rel_path": d["rel_path"],
                "theorem_name": d["name"],
                "tactics": d["tactics"],
                "prompt": (
                    f"Topic: {d['topic_family']}\n"
                    f"Module context imports:\n{imp_preview}\n\n"
                    f"Complete this Lean 4.36.0 proof with zero `sorry` and CI-clean tactics:\n"
                    f"```lean\n{d['signature']} := by\n```"
                ),
                "answer": f"```lean\n{d['full_block']}\n```",
            }
        )

    for idx, d in enumerate(sel_holdout, 1):
        imp_preview = "\n".join(f"import {m}" for m in d["imports"][:8])
        holdout_records.append(
            {
                "id": f"gb_lean_ho_{idx:04d}",
                "split": "holdout",
                "category": "goal_to_proof",
                "topic_family": d["topic_family"],
                "rel_path": d["rel_path"],
                "theorem_name": d["name"],
                "tactics": d["tactics"],
                "prompt": (
                    f"Topic: {d['topic_family']}\n"
                    f"Module context imports:\n{imp_preview}\n\n"
                    f"Complete this Lean 4.36.0 proof with zero `sorry` and CI-clean tactics:\n"
                    f"```lean\n{d['signature']} := by\n```"
                ),
                "answer": f"```lean\n{d['full_block']}\n```",
            }
        )

    # Append strictly disjoint Red-Blue Obstruction & CI-Fix items
    for item in RED_BLUE_OBSTRUCTION_CORPUS:
        if item["split"] == "train":
            train_records.append(dict(item))
        else:
            holdout_records.append(dict(item))

    # Append strictly external kernel-gradable Lean 4.36.0 holdout suite (never in train)
    for item in KERNEL_GRADABLE_FORMAL_HOLDOUT:
        rec = dict(item)
        rec["split"] = "holdout"
        rec["category"] = "kernel_gradable_lean4"
        holdout_records.append(rec)

    # Assert strict file disjointness between train and holdout `goal_to_proof` records
    train_files = {r["rel_path"] for r in train_records if r.get("rel_path")}
    holdout_files = {r["rel_path"] for r in holdout_records if r.get("rel_path")}
    overlap = train_files & holdout_files
    if overlap:
        raise RuntimeError(f"Data leakage detected between train and holdout files: {sorted(overlap)[:5]}")

    train_path = output_dir / "goldbach_formal_train_v1.jsonl"
    holdout_path = output_dir / "goldbach_formal_holdout_v1.jsonl"
    manifest_path = output_dir / "goldbach_formal_manifest_v1.json"

    def _write_jsonl(path: Path, rows: Sequence[Dict[str, Any]]) -> str:
        payload = "\n".join(json.dumps(r, ensure_ascii=False, sort_keys=True) for r in rows) + "\n"
        path.write_text(payload, encoding="utf-8", newline="\n")
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()

    train_sha = _write_jsonl(train_path, train_records)
    holdout_sha = _write_jsonl(holdout_path, holdout_records)

    manifest: Dict[str, Any] = {
        "schema_version": "goldbach_to_das_v1",
        "files_scanned": files_scanned,
        "total_verified_bytes": total_bytes,
        "total_verified_lines": total_lines,
        "topic_file_counts": dict(sorted(topic_file_counts.items())),
        "total_extracted_train_pool": len(all_extracted_train),
        "total_extracted_holdout_pool": len(all_extracted_holdout),
        "selected_train_count": len(train_records),
        "selected_holdout_count": len(holdout_records),
        "kernel_gradable_holdout_count": len(KERNEL_GRADABLE_FORMAL_HOLDOUT),
        "red_blue_train_count": sum(1 for r in RED_BLUE_OBSTRUCTION_CORPUS if r["split"] == "train"),
        "red_blue_holdout_count": sum(1 for r in RED_BLUE_OBSTRUCTION_CORPUS if r["split"] == "holdout"),
        "file_leakage_overlap_count": 0,
        "top_tactics": tactic_counts.most_common(20),
        "train_jsonl": train_path.name,
        "train_sha256": train_sha,
        "holdout_jsonl": holdout_path.name,
        "holdout_sha256": holdout_sha,
    }
    manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    return manifest


def main() -> None:
    parser = argparse.ArgumentParser(description="Harvest remote-verified Lean 4.36.0 proofs into DAS evolution datasets.")
    parser.add_argument("--proofs-root", type=str, default="", help="Path to goldbach-verified-lean4-proofs checkout.")
    parser.add_argument(
        "--output-dir",
        type=str,
        default=str(Path(__file__).resolve().parent.parent / "datasets"),
        help="Destination directory for frozen train/holdout JSONL and manifest.",
    )
    parser.add_argument("--max-train-lemmas", type=int, default=240)
    parser.add_argument("--max-holdout-lemmas", type=int, default=60)
    args = parser.parse_args()

    explicit = Path(args.proofs_root) if args.proofs_root else None
    root = discover_verified_proofs_root(explicit)
    manifest = harvest_verified_lean_corpus(
        proofs_root=root,
        output_dir=Path(args.output_dir),
        max_train_lemmas=args.max_train_lemmas,
        max_holdout_lemmas=args.max_holdout_lemmas,
    )
    print(json.dumps(manifest, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
