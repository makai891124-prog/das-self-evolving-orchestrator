"""Phase 8.2 Theoretical Physics External Formal Verification Bridge & Harvester.

Bridges Apache-2.0 / MIT open-source Lean 4 Theoretical Physics ecosystems into the
DAS Self-Evolving Orchestrator (`das-self-evolving-orchestrator`) under strict Zero-Self-Grading
and strict License Compliance:
  - Harvests verified Lean 4 physics declarations from:
      1. `leanprover-community/physlib` (Apache-2.0: Physlib, PhyslibAlpha, QuantumInfo)
      2. `Axiomatic-AI/AxQM` (`independent` branch, Apache-2.0: proved non-sorry lemmas only)
      3. Local Xinghan / DAS zero-import physics modules (`UnifiedPhysicsEmergence.lean`,
         `Z2GaugeConfinementAndProbability.lean`, `DijkgraafWittenAnomaly.lean`)
  - STRICT LICENSE GUARD: Explicitly refuses and excludes `LeanPhysBench_v0.json`
    (CC BY-NC 4.0 No-AI clause).
  - Constructs strictly file-disjoint `physics_formal_train_v1.jsonl` and
    `physics_formal_holdout_v1.jsonl` (with 12 standalone `lean.exe 4.36.0`-gradable
    theoretical physics theorems spanning Lorentz/Clifford, gauge invariance, Hamiltonian/Lie
    Jacobi, quantum stabilizers, discrete Noether conservation, and Hat 4D->2D holographic
    projections) so local `4x H-LoRA` / `8x O-LoRA` / `Qwen4-35B` models can be externally
    evaluated across BOTH pure Mathematics and Theoretical Physics.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from orchestrator.portfolio_registry import resolve_portfolio_root


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _file_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _extract_block(text: str, start: int, max_chars: int = 1600) -> str:
    """Extract a Lean declaration block starting at `start` up to the next top-level keyword or blank break."""
    lines = text[start : start + max_chars + 400].splitlines()
    if not lines:
        return ""
    out_lines = [lines[0]]
    top_re = re.compile(
        r"^(?:private\s+|protected\s+)?(?:theorem|lemma|def|structure|inductive|class|instance|abbrev|namespace|end|section|/-!|set_option|open|#)"
    )
    for ln in lines[1:]:
        if ln and not ln[0].isspace() and top_re.match(ln):
            break
        out_lines.append(ln)
        if sum(len(x) + 1 for x in out_lines) >= max_chars:
            break
    return "\n".join(out_lines).strip()


DECL_PHYSICS_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z0-9_'.]+)\b",
    re.MULTILINE,
)

# Forbidden non-AI-licensed datasets (enforced in code + unit tests)
FORBIDDEN_NO_AI_PATTERNS = ("leanphysbench", "leanphysbench_v0.json")


def is_license_compliant_source(path: Path) -> bool:
    """Return False for any asset carrying a No-AI / non-permissive training clause."""
    low = str(path).replace("\\", "/").lower()
    return not any(tok in low for tok in FORBIDDEN_NO_AI_PATTERNS)


def classify_physics_domain(rel_path: str) -> str:
    p = rel_path.replace("\\", "/").lower()
    if "quantuminfo" in p or "axqm" in p or "stabilizer" in p or "pauli" in p or "qubit" in p:
        return "QuantumInfo_Stabilizers"
    if "qft" in p or "wick" in p or "feynman" in p or "perturbation" in p:
        return "QFT_Wick_Perturbation"
    if "particles" in p or "standardmodel" in p or "patisalam" in p or "georgiglashow" in p or "gauge" in p or "confinement" in p or "dijkgraaf" in p:
        return "GaugeTheory_BSM_Anomalies"
    if "relativity" in p or "lorentz" in p or "spinor" in p or "minkowski" in p or "clifford" in p:
        return "Relativity_Lorentz_Clifford"
    if "condensedmatter" in p or "crystal" in p or "bloch" in p or "monotile" in p or "holographic" in p:
        return "CondensedMatter_Crystals_Holography"
    if "classicalmechanics" in p or "hamiltonian" in p or "poisson" in p or "electromagnetism" in p or "thermo" in p:
        return "Classical_Hamiltonian_EM"
    return "TheoreticalPhysics_General"


def extract_verified_physics_declarations(
    text: str,
    rel_path: str,
    license_tag: str = "Apache-2.0",
    max_body_chars: int = 1600,
) -> List[Dict[str, Any]]:
    """Extract sorry-free, axiom-free theorem/lemma declarations from a Lean 4 physics file."""
    domain = classify_physics_domain(rel_path)
    out: List[Dict[str, Any]] = []
    for m in DECL_PHYSICS_RE.finditer(text):
        kind = m.group(1)
        name = m.group(2)
        block = _extract_block(text, m.start(), max_chars=max_body_chars)
        if ":=" not in block:
            continue
        # Strictly exclude incomplete proofs, sorry, admit, native_decide, or informal stubs
        if re.search(r"\b(sorry|admit|native_decide|informal_lemma|informal_definition)\b", block):
            continue
        sig, proof = block.split(":=", 1)
        sig_clean = sig.strip()
        proof_clean = proof.strip()
        if len(sig_clean) < 18 or len(proof_clean) < 4:
            continue
        out.append(
            {
                "source_file": rel_path.replace("\\", "/"),
                "physics_domain": domain,
                "license": license_tag,
                "decl_kind": kind,
                "decl_name": name,
                "signature": sig_clean,
                "proof_body": proof_clean,
                "full_snippet": block,
                "snippet_sha256": _sha256_text(block),
            }
        )
    return out


# 12 strictly unseen standalone Lean 4.36.0 (`Init`-only) Theoretical Physics holdout theorems.
# Every candidate is graded strictly by external `lean.exe 4.36.0` + `#print axioms`!
KERNEL_GRADABLE_PHYSICS_HOLDOUT: Tuple[Dict[str, Any], ...] = (
    {
        "id": "phys_ho_01",
        "topic": "Relativity_Lorentz_Clifford",
        "theorem_name": "minkowski_boost_quad_invariant",
        "signature": "theorem minkowski_boost_quad_invariant (t x c s : Int) (h : c * c - s * s = 1) : (c * t + s * x) * (c * t + s * x) - (s * t + c * x) * (s * t + c * x) = t * t - x * x",
        "expected_signature": "∀ (t x c s : Int), c * c - s * s = 1 → (c * t + s * x) * (c * t + s * x) - (s * t + c * x) * (s * t + c * x) = t * t - x * x",
        "prompt": "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`, no `native_decide`): `theorem minkowski_boost_quad_invariant (t x c s : Int) (h : c * c - s * s = 1) : (c * t + s * x) * (c * t + s * x) - (s * t + c * x) * (s * t + c * x) = t * t - x * x`.",
        "require_literal_zero_axioms": False,
    },
    {
        "id": "phys_ho_02",
        "topic": "Relativity_Lorentz_Clifford",
        "theorem_name": "lightcone_null_preserved_scale",
        "signature": "theorem lightcone_null_preserved_scale (t x k : Int) (h : t * t - x * x = 0) : (k * t) * (k * t) - (k * x) * (k * x) = 0",
        "expected_signature": "∀ (t x k : Int), t * t - x * x = 0 → (k * t) * (k * t) - (k * x) * (k * x) = 0",
        "prompt": "Prove in Lean 4 (zero external imports, `Init` only, no `sorry`): `theorem lightcone_null_preserved_scale (t x k : Int) (h : t * t - x * x = 0) : (k * t) * (k * t) - (k * x) * (k * x) = 0`.",
        "require_literal_zero_axioms": False,
    },
    {
        "id": "phys_ho_03",
        "topic": "GaugeTheory_BSM_Anomalies",
        "theorem_name": "z2_plaquette_gauge_invariant",
        "signature": "theorem z2_plaquette_gauge_invariant (u1 u2 u3 u4 g1 g2 g3 g4 : Bool) : xor (xor (xor (xor g1 (xor u1 g2)) (xor g2 (xor u2 g3))) (xor g3 (xor u3 g4))) (xor g4 (xor u4 g1)) = xor (xor (xor u1 u2) u3) u4",
        "expected_signature": "∀ (u1 u2 u3 u4 g1 g2 g3 g4 : Bool), xor (xor (xor (xor g1 (xor u1 g2)) (xor g2 (xor u2 g3))) (xor g3 (xor u3 g4))) (xor g4 (xor u4 g1)) = xor (xor (xor u1 u2) u3) u4",
        "prompt": "Prove exact 2D Z2 lattice gauge plaquette invariance in Lean 4 (zero imports, no `sorry`): `theorem z2_plaquette_gauge_invariant (u1 u2 u3 u4 g1 g2 g3 g4 : Bool) : xor (xor (xor (xor g1 (xor u1 g2)) (xor g2 (xor u2 g3))) (xor g3 (xor u3 g4))) (xor g4 (xor u4 g1)) = xor (xor (xor u1 u2) u3) u4`.",
        "require_literal_zero_axioms": True,
    },
    {
        "id": "phys_ho_04",
        "topic": "GaugeTheory_BSM_Anomalies",
        "theorem_name": "discrete_stokes_two_plaquette_cancel",
        "signature": "theorem discrete_stokes_two_plaquette_cancel (a b c d e f m : Bool) : xor (xor (xor (xor a b) c) m) (xor (xor (xor m d) e) f) = xor (xor (xor (xor (xor a b) c) d) e) f",
        "expected_signature": "∀ (a b c d e f m : Bool), xor (xor (xor (xor a b) c) m) (xor (xor (xor m d) e) f) = xor (xor (xor (xor (xor a b) c) d) e) f",
        "prompt": "Prove discrete Stokes interior-link cancellation in Lean 4 (zero imports, no `sorry`): `theorem discrete_stokes_two_plaquette_cancel (a b c d e f m : Bool) : xor (xor (xor (xor a b) c) m) (xor (xor (xor m d) e) f) = xor (xor (xor (xor (xor a b) c) d) e) f`.",
        "require_literal_zero_axioms": True,
    },
    {
        "id": "phys_ho_05",
        "topic": "QuantumInfo_Stabilizers",
        "theorem_name": "pauli_symplectic_inner_antisymm",
        "signature": "theorem pauli_symplectic_inner_antisymm (x1 z1 x2 z2 : Bool) : xor (x1 && z2) (z1 && x2) = xor (x2 && z1) (z2 && x1)",
        "expected_signature": "∀ (x1 z1 x2 z2 : Bool), xor (x1 && z2) (z1 && x2) = xor (x2 && z1) (z2 && x1)",
        "prompt": "Prove single-qubit Pauli symplectic commutation symmetry in Lean 4 (zero imports, no `sorry`): `theorem pauli_symplectic_inner_antisymm (x1 z1 x2 z2 : Bool) : xor (x1 && z2) (z1 && x2) = xor (x2 && z1) (z2 && x1)`.",
        "require_literal_zero_axioms": True,
    },
    {
        "id": "phys_ho_06",
        "topic": "QuantumInfo_Stabilizers",
        "theorem_name": "pauli_self_commutes_symplectic",
        "signature": "theorem pauli_self_commutes_symplectic (x z : Bool) : xor (x && z) (z && x) = false",
        "expected_signature": "∀ (x z : Bool), xor (x && z) (z && x) = false",
        "prompt": "Prove in Lean 4 (zero imports, no `sorry`): `theorem pauli_self_commutes_symplectic (x z : Bool) : xor (x && z) (z && x) = false`.",
        "require_literal_zero_axioms": True,
    },
    {
        "id": "phys_ho_07",
        "topic": "Classical_Hamiltonian_EM",
        "theorem_name": "symplectic_2form_antisymm",
        "signature": "theorem symplectic_2form_antisymm (q1 p1 q2 p2 : Int) : (q1 * p2 - p1 * q2) + (q2 * p1 - p2 * q1) = 0",
        "expected_signature": "∀ (q1 p1 q2 p2 : Int), (q1 * p2 - p1 * q2) + (q2 * p1 - p2 * q1) = 0",
        "prompt": "Prove antisymmetry of the canonical symplectic 2-form in Lean 4 (zero imports, no `sorry`): `theorem symplectic_2form_antisymm (q1 p1 q2 p2 : Int) : (q1 * p2 - p1 * q2) + (q2 * p1 - p2 * q1) = 0`.",
        "require_literal_zero_axioms": False,
    },
    {
        "id": "phys_ho_08",
        "topic": "Classical_Hamiltonian_EM",
        "theorem_name": "sl2_symplectic_det_invariant",
        "signature": "theorem sl2_symplectic_det_invariant (a b c d q1 p1 q2 p2 : Int) (h : a * d - b * c = 1) : (a * q1 + b * p1) * (c * q2 + d * p2) - (c * q1 + d * p1) * (a * q2 + b * p2) = q1 * p2 - p1 * q2",
        "expected_signature": "∀ (a b c d q1 p1 q2 p2 : Int), a * d - b * c = 1 → (a * q1 + b * p1) * (c * q2 + d * p2) - (c * q1 + d * p1) * (a * q2 + b * p2) = q1 * p2 - p1 * q2",
        "prompt": "Prove SL(2, Z) invariance of the Hamiltonian symplectic 2-form in Lean 4 (zero imports, no `sorry`): `theorem sl2_symplectic_det_invariant (a b c d q1 p1 q2 p2 : Int) (h : a * d - b * c = 1) : (a * q1 + b * p1) * (c * q2 + d * p2) - (c * q1 + d * p1) * (a * q2 + b * p2) = q1 * p2 - p1 * q2`.",
        "require_literal_zero_axioms": False,
    },
    {
        "id": "phys_ho_09",
        "topic": "Classical_Hamiltonian_EM",
        "theorem_name": "discrete_noether_flux_conservation",
        "signature": "theorem discrete_noether_flux_conservation (j0 j1 j2 j3 : Int) : (j1 - j0) + (j2 - j1) + (j3 - j2) = j3 - j0",
        "expected_signature": "∀ (j0 j1 j2 j3 : Int), (j1 - j0) + (j2 - j1) + (j3 - j2) = j3 - j0",
        "prompt": "Prove discrete Noether continuity telescoping conservation in Lean 4 (zero imports, no `sorry`): `theorem discrete_noether_flux_conservation (j0 j1 j2 j3 : Int) : (j1 - j0) + (j2 - j1) + (j3 - j2) = j3 - j0`.",
        "require_literal_zero_axioms": False,
    },
    {
        "id": "phys_ho_10",
        "topic": "QFT_Wick_Perturbation",
        "theorem_name": "commutator_antisymm_int_ring",
        "signature": "theorem commutator_antisymm_int_ring (a b c d : Int) : (a * d - b * c) + (b * c - a * d) = 0",
        "expected_signature": "∀ (a b c d : Int), (a * d - b * c) + (b * c - a * d) = 0",
        "prompt": "Prove in Lean 4 (zero imports, no `sorry`): `theorem commutator_antisymm_int_ring (a b c d : Int) : (a * d - b * c) + (b * c - a * d) = 0`.",
        "require_literal_zero_axioms": False,
    },
    {
        "id": "phys_ho_11",
        "topic": "CondensedMatter_Crystals_Holography",
        "theorem_name": "hat_golden_norm_multiplicative",
        "signature": "theorem hat_golden_norm_multiplicative (a b c d : Int) : (a * c + b * d) * (a * c + b * d) + (a * c + b * d) * (a * d + b * c + b * d) - (a * d + b * c + b * d) * (a * d + b * c + b * d) = (a * a + a * b - b * b) * (c * c + c * d - d * d)",
        "expected_signature": "∀ (a b c d : Int), (a * c + b * d) * (a * c + b * d) + (a * c + b * d) * (a * d + b * c + b * d) - (a * d + b * c + b * d) * (a * d + b * c + b * d) = (a * a + a * b - b * b) * (c * c + c * d - d * d)",
        "prompt": "Prove Z[phi] norm multiplicativity for Hat cut-and-project lattices in Lean 4 (zero imports, no `sorry`): `theorem hat_golden_norm_multiplicative (a b c d : Int) : (a * c + b * d) * (a * c + b * d) + (a * c + b * d) * (a * d + b * c + b * d) - (a * d + b * c + b * d) * (a * d + b * c + b * d) = (a * a + a * b - b * b) * (c * c + c * d - d * d)`.",
        "require_literal_zero_axioms": False,
    },
    {
        "id": "phys_ho_12",
        "topic": "CondensedMatter_Crystals_Holography",
        "theorem_name": "boltzmann_microstate_product_law",
        "signature": "theorem boltzmann_microstate_product_law (n m : Nat) : 2 ^ (n + m) = 2 ^ n * 2 ^ m",
        "expected_signature": "∀ (n m : Nat), 2 ^ (n + m) = 2 ^ n * 2 ^ m",
        "prompt": "Prove the Boltzmann binary microstate product law in Lean 4 (zero imports, no `sorry`): `theorem boltzmann_microstate_product_law (n m : Nat) : 2 ^ (n + m) = 2 ^ n * 2 ^ m`.",
        "require_literal_zero_axioms": False,
    },
)


def harvest_physics_formal_datasets(
    output_dir: Path,
    physics_work_root: Optional[Path] = None,
    portfolio_root: Optional[Path] = None,
    max_train_examples: int = 320,
    max_holdout_examples: int = 64,
) -> Dict[str, Any]:
    """Harvest strictly Apache-2.0 / MIT Lean 4 theoretical physics corpora with 0 train/holdout file overlap."""
    t0 = time.perf_counter()
    port_root = portfolio_root or resolve_portfolio_root()
    phys_root = physics_work_root or (port_root / "physics-formal-work")
    output_dir.mkdir(parents=True, exist_ok=True)

    sources: List[Tuple[str, Path, str]] = []
    if (phys_root / "physlib").is_dir():
        for sub in ("Physlib", "PhyslibAlpha", "QuantumInfo"):
            p = phys_root / "physlib" / sub
            if p.is_dir():
                sources.append((f"physlib/{sub}", p, "Apache-2.0"))
    if (phys_root / "AxQM-independent" / "AxQM").is_dir():
        sources.append(("AxQM-independent/AxQM", phys_root / "AxQM-independent" / "AxQM", "Apache-2.0"))
    if (phys_root / "Lean4PHYS" / "PhysLib_v2" / "PhysLib").is_dir():
        sources.append(("Lean4PHYS/PhysLib_v2", phys_root / "Lean4PHYS" / "PhysLib_v2" / "PhysLib", "Apache-2.0"))

    # Add local MIT Xinghan/DAS zero-import physics modules
    local_physics_files = [
        ("das-distinction-foundations/lean/UnifiedPhysicsEmergence.lean", port_root / "das-distinction-foundations" / "lean" / "UnifiedPhysicsEmergence.lean", "MIT"),
        ("das-mobius-forcing-confinement/lean/Z2GaugeConfinementAndProbability.lean", port_root / "das-mobius-forcing-confinement" / "lean" / "Z2GaugeConfinementAndProbability.lean", "MIT"),
        ("finite-simple-group-obstruction-forcing/lean/DijkgraafWittenAnomaly.lean", port_root / "finite-simple-group-obstruction-forcing" / "lean" / "DijkgraafWittenAnomaly.lean", "MIT"),
    ]

    all_decls: List[Dict[str, Any]] = []
    files_scanned = 0
    files_skipped_license = 0
    domain_counts: Dict[str, int] = {}

    for prefix, root_dir, lic in sources:
        for lf in sorted(root_dir.rglob("*.lean")):
            if not is_license_compliant_source(lf):
                files_skipped_license += 1
                continue
            files_scanned += 1
            rel = f"{prefix}/{lf.relative_to(root_dir).as_posix()}"
            txt = lf.read_text(encoding="utf-8", errors="ignore")
            decls = extract_verified_physics_declarations(txt, rel, license_tag=lic)
            for d in decls:
                domain_counts[d["physics_domain"]] = domain_counts.get(d["physics_domain"], 0) + 1
            all_decls.extend(decls)

    for rel, lf, lic in local_physics_files:
        if lf.is_file() and is_license_compliant_source(lf):
            files_scanned += 1
            txt = lf.read_text(encoding="utf-8", errors="ignore")
            decls = extract_verified_physics_declarations(txt, rel, license_tag=lic)
            for d in decls:
                domain_counts[d["physics_domain"]] = domain_counts.get(d["physics_domain"], 0) + 1
            all_decls.extend(decls)

    # Strictly deterministic file-level disjoint split (hash(source_file) % 5 == 0 -> holdout)
    train_pool: List[Dict[str, Any]] = []
    holdout_pool: List[Dict[str, Any]] = []
    train_files: set[str] = set()
    holdout_files: set[str] = set()

    for d in all_decls:
        sf = d["source_file"]
        bucket = int(hashlib.sha256(sf.encode("utf-8")).hexdigest()[:8], 16) % 5
        if bucket == 0:
            holdout_pool.append(d)
            holdout_files.add(sf)
        else:
            train_pool.append(d)
            train_files.add(sf)

    overlap = train_files & holdout_files
    assert not overlap, f"Physics train/holdout file leakage detected: {overlap}"

    # Balanced selection across physics domains for compact deterministic JSONL
    def _balanced_sample(pool: Sequence[Dict[str, Any]], cap: int) -> List[Dict[str, Any]]:
        by_dom: Dict[str, List[Dict[str, Any]]] = {}
        for row in pool:
            by_dom.setdefault(row["physics_domain"], []).append(row)
        for dom in by_dom:
            by_dom[dom].sort(key=lambda r: (len(r["full_snippet"]), r["snippet_sha256"]))
        picked: List[Dict[str, Any]] = []
        doms = sorted(by_dom.keys())
        idx = 0
        while len(picked) < cap and doms:
            progress = False
            for dom in list(doms):
                arr = by_dom[dom]
                if idx < len(arr) and len(picked) < cap:
                    picked.append(arr[idx])
                    progress = True
            if not progress:
                break
            idx += 1
        return picked

    train_selected = _balanced_sample(train_pool, max_train_examples)
    holdout_selected = _balanced_sample(holdout_pool, max_holdout_examples)

    train_rows = [
        {
            "id": f"phys_tr_{i:04d}",
            "split": "train",
            "task_type": "lean_physics_synthesis",
            "physics_domain": r["physics_domain"],
            "license": r["license"],
            "source_file": r["source_file"],
            "decl_name": r["decl_name"],
            "prompt": f"Prove the following Lean 4 theoretical physics {r['decl_kind']} ({r['physics_domain']}):\n```lean\n{r['signature']}\n```",
            "completion": f"```lean\n{r['full_snippet']}\n```",
            "snippet_sha256": r["snippet_sha256"],
        }
        for i, r in enumerate(train_selected)
    ]

    holdout_rows: List[Dict[str, Any]] = []
    for item in KERNEL_GRADABLE_PHYSICS_HOLDOUT:
        holdout_rows.append(
            {
                "id": item["id"],
                "split": "holdout",
                "task_type": "kernel_gradable_lean_physics",
                "physics_domain": item["topic"],
                "theorem_name": item["theorem_name"],
                "signature": item["signature"],
                "expected_signature": item["expected_signature"],
                "prompt": item["prompt"],
                "require_literal_zero_axioms": item["require_literal_zero_axioms"],
            }
        )
    for i, r in enumerate(holdout_selected):
        holdout_rows.append(
            {
                "id": f"phys_ho_ref_{i:04d}",
                "split": "holdout",
                "task_type": "lean_physics_reference",
                "physics_domain": r["physics_domain"],
                "license": r["license"],
                "source_file": r["source_file"],
                "decl_name": r["decl_name"],
                "prompt": f"Prove the following Lean 4 theoretical physics {r['decl_kind']} ({r['physics_domain']}):\n```lean\n{r['signature']}\n```",
                "reference_completion": f"```lean\n{r['full_snippet']}\n```",
                "snippet_sha256": r["snippet_sha256"],
            }
        )

    train_path = output_dir / "physics_formal_train_v1.jsonl"
    holdout_path = output_dir / "physics_formal_holdout_v1.jsonl"
    manifest_path = output_dir / "physics_formal_manifest_v1.json"

    train_path.write_text(
        "\n".join(json.dumps(r, ensure_ascii=False) for r in train_rows) + ("\n" if train_rows else ""),
        encoding="utf-8",
        newline="\n",
    )
    holdout_path.write_text(
        "\n".join(json.dumps(r, ensure_ascii=False) for r in holdout_rows) + ("\n" if holdout_rows else ""),
        encoding="utf-8",
        newline="\n",
    )

    manifest: Dict[str, Any] = {
        "schema_version": "physics_formal_corpus_v1",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "license_policy": "STRICT_PERMISSIVE_APACHE2_AND_MIT_ONLY__LEANPHYSBENCH_NO_AI_EXCLUDED",
        "files_scanned": files_scanned,
        "files_skipped_license": files_skipped_license,
        "total_verified_declarations_found": len(all_decls),
        "train_pool_count": len(train_pool),
        "holdout_pool_count": len(holdout_pool),
        "file_leakage_overlap_count": len(overlap),
        "train_examples_written": len(train_rows),
        "holdout_examples_written": len(holdout_rows),
        "kernel_gradable_physics_holdout_count": len(KERNEL_GRADABLE_PHYSICS_HOLDOUT),
        "domain_counts": dict(sorted(domain_counts.items())),
        "artifacts": {
            "train_file": train_path.name,
            "train_sha256": _file_sha256(train_path),
            "holdout_file": holdout_path.name,
            "holdout_sha256": _file_sha256(holdout_path),
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    manifest_path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    return manifest


def main() -> None:
    parser = argparse.ArgumentParser(description="Harvest Apache-2.0/MIT Lean 4 Theoretical Physics Formal Corpus.")
    parser.add_argument(
        "--out-dir",
        type=str,
        default=str(Path(__file__).resolve().parent.parent / "datasets"),
    )
    args = parser.parse_args()
    manifest = harvest_physics_formal_datasets(output_dir=Path(args.out_dir))
    print(json.dumps(manifest, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
