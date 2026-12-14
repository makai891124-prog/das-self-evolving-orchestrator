"""Machine-verifiable registry of all 18 sibling open-source repositories across Layers L1-L5,
plus duplicate-directory quarantine and secret-state physical isolation rules.
"""

from __future__ import annotations

import os
import subprocess
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


@dataclass(frozen=True)
class RepoSpec:
    name: str
    layer: str
    role: str
    has_lean4: bool
    lean_subdir: Optional[str]
    test_cmd: Optional[Tuple[str, ...]]
    primary_in_portfolio: bool = True


# Canonical 18-repository open-source portfolio (+ this top-level orchestrator = 19)
PORTFOLIO_SPECS: Tuple[RepoSpec, ...] = (
    # Layer L1: Formal Ground-Truth & Mathematical Oracles
    RepoSpec(
        name="finite-simple-group-obstruction-forcing",
        layer="L1_Formal_Ground_Truth",
        role="12-module literal zero-axiom [] Lean 4.36.0 micro-kernel (ZeroAxiomCore), COTG theorems & Z-SNF",
        has_lean4=True,
        lean_subdir="lean",
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
    RepoSpec(
        name="das-distinction-foundations",
        layer="L1_Formal_Ground_Truth",
        role="18-module zero-import Lean foundations (Yoneda, Clifford, DeltaNet/TTT orthogonality)",
        has_lean4=True,
        lean_subdir="lean",
        test_cmd=None,
    ),
    RepoSpec(
        name="das-mathpy-universal-toolkit",
        layer="L1_Formal_Ground_Truth",
        role="17-discipline Lean 4.36.0 & Python/CUDA certifying math toolkit + 456 mathpy challenge auditor",
        has_lean4=True,
        lean_subdir="lean",
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
    RepoSpec(
        name="mathpy",
        layer="L1_Formal_Ground_Truth",
        role="Read-only upstream AI math corpus mirror providing 456 Lean Comparator sorry challenges",
        has_lean4=True,
        lean_subdir="lean",
        test_cmd=None,
    ),
    RepoSpec(
        name="das-mobius-forcing-confinement",
        layer="L1_Formal_Ground_Truth",
        role="Discrete RP^1 Mobius bundle intuitionistic poset forcing & 2D Z_2 lattice gauge verification",
        has_lean4=True,
        lean_subdir="lean",
        test_cmd=None,
    ),
    # Layer L2: Structured Neural & Hypercomplex Substrates
    RepoSpec(
        name="quat-qft-sim",
        layer="L2_Structured_Models",
        role="QuatSO4-v2-Hybrid-350M (beats matched RoPE at 2B tokens & 16K extrap), qcuda v3 & Q-EvoEngine v2",
        has_lean4=True,
        lean_subdir="formal",
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
    RepoSpec(
        name="das-hypercomplex-matrix-agi",
        layer="L2_Structured_Models",
        role="74-theorem Cayley-Dickson/Albert Lean 4.36.0 library & 4x H-LoRA / 8x O-LoRA QLoRA adapters",
        has_lean4=True,
        lean_subdir="lean",
        test_cmd=None,
    ),
    RepoSpec(
        name="das-tensegrity-os",
        layer="L2_Structured_Models",
        role="Symplectic reversible O(1)-activation ternary LM & non-von-Neumann mmap operator arena",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=None,
    ),
    RepoSpec(
        name="H2Q-Transformer",
        layer="L2_Structured_Models",
        role="Historical shared Kronecker-Hamilton Byte-LM baseline (retained as negative scaling prior)",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=None,
    ),
    # Layer L3: Exact Multi-Path Quantum/Algebraic Simulators & Bare-Metal JIT
    RepoSpec(
        name="das-quantum-advantage",
        layer="L3_Exact_Oracles_And_JIT",
        role="Zero-crate Rust SpecPoint192, Z_4 Gauss-sum IQP, 156Q digital twin & W^X AVX2 .btec JIT",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=None,
    ),
    RepoSpec(
        name="hyperssm_massive_qsim",
        layer="L3_Exact_Oracles_And_JIT",
        role="1024Q SO(2n) Majorana adjoint scan, 127Q Pauli propagation & 50Q BQP cliff monitor",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=None,
    ),
    RepoSpec(
        name="quat-qec-sim",
        layer="L3_Exact_Oracles_And_JIT",
        role="Deterministic complex-free quaternion statevector & surface/stabilizer QEC channel reference",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
    # Layer L4: Local Heterogeneous LLM Inference Serving
    RepoSpec(
        name="qwen4-hyperstream",
        layer="L4_Local_Model_Serving",
        role="3-tier VRAM/RAM/NVMe Rust engine for 56 GiB Qwen4-35B-A3B-FP8 + cosine-gated online TTT",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=None,
    ),
    # Layer L5: Unified Mission Spine, Evolution Loops & Sealed Audits
    RepoSpec(
        name="DAS-AGI",
        layer="L5_Autonomous_Spine",
        role="Authoritative T01-T22 unified mission runtime, PEP-578 patch sandbox, skill lifecycle & sealed eval",
        has_lean4=True,
        lean_subdir="hyperworld_lean",
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
    RepoSpec(
        name="manhua-agi-roadmap-and-audits",
        layer="L5_Autonomous_Spine",
        role="T01-T22 machine receipts, transfer probes, local resource index & sealed blind evaluation vaults",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=None,
    ),
    RepoSpec(
        name="das-unified-ql-agi",
        layer="L5_Autonomous_Spine",
        role="TCOP Cech coboundary obstruction detector, EvolutionGovernanceNoGo Lean proofs & H/O-LoRA runner",
        has_lean4=True,
        lean_subdir="lean",
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
    RepoSpec(
        name="das-autoevolve-agi",
        layer="L5_Autonomous_Spine",
        role="MAP-Elites/OpenEvolve genome database, OrthogonalTTTAdapter & disjoint-span continual eval harness",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
    RepoSpec(
        name="das-vital-agi",
        layer="L5_Autonomous_Spine",
        role="ResourceHomeostasisGovernor, 10,240-bit Kanerva HDC cortex, .btec evolver & wake-sleep consolidator",
        has_lean4=False,
        lean_subdir=None,
        test_cmd=("-B", "-m", "unittest", "discover", "-s", "tests"),
    ),
)

# Standalone duplicate folders in the parent directory that must NOT be double-counted or mutated
QUARANTINED_DUPLICATE_DIRS: Tuple[str, ...] = (
    "quat_qec_sim",
    "manhua_agi_roadmap",
    "manhua_transfer_review",
)

# Sensitive runtime credential/state folders strictly off-limits to unattended evolution agents
FORBIDDEN_SECRET_STATE_RELPATHS: Tuple[str, ...] = (
    "live_llm_state",
    "DAS-AGI/rust_live_llm/live_llm_state",
)

# Sealed evaluation partitions strictly off-limits to candidate generation & selection loops
SEALED_VAULT_RELPATHS: Tuple[str, ...] = (
    "manhua-agi-roadmap-and-audits/manhua_agi_roadmap/sealed_eval",
    "manhua_agi_roadmap/sealed_eval",
)


# Read-only upstream corpus mirrors that may be read for challenges but NEVER mutated
READONLY_MIRROR_DIRS: Tuple[str, ...] = ("mathpy",)


def resolve_portfolio_root(explicit_root: Optional[Path] = None) -> Path:
    if explicit_root is not None:
        return explicit_root.resolve()
    env_root = os.environ.get("DAS_PORTFOLIO_ROOT")
    if env_root:
        return Path(env_root).resolve()
    return Path(__file__).resolve().parents[2]


def assert_path_allowed_for_evolution(
    target_path: Path,
    portfolio_root: Optional[Path] = None,
    for_mutation: bool = True,
) -> None:
    """Raise PermissionError if `target_path` touches forbidden secrets, sealed vaults,
    quarantined duplicate folders, or (when `for_mutation=True`) read-only upstream mirrors.
    """
    root = resolve_portfolio_root(portfolio_root)
    resolved = target_path.resolve()
    for rel in FORBIDDEN_SECRET_STATE_RELPATHS:
        forbidden = (root / rel).resolve()
        if resolved == forbidden or forbidden in resolved.parents:
            raise PermissionError(f"SECRET_ISOLATION_VIOLATION: Access to '{rel}' is forbidden in unattended runs.")
    for rel in SEALED_VAULT_RELPATHS:
        sealed = (root / rel).resolve()
        if resolved == sealed or sealed in resolved.parents:
            raise PermissionError(f"SEALED_VAULT_VIOLATION: Access to '{rel}' is forbidden during evolution.")
    for rel in QUARANTINED_DUPLICATE_DIRS:
        quar = (root / rel).resolve()
        if resolved == quar or quar in resolved.parents:
            raise PermissionError(f"QUARANTINED_DUPLICATE_VIOLATION: Access to duplicate dir '{rel}' is forbidden.")
    if for_mutation:
        for rel in READONLY_MIRROR_DIRS:
            ro = (root / rel).resolve()
            if resolved == ro or ro in resolved.parents:
                raise PermissionError(f"READONLY_MIRROR_VIOLATION: Mutation of upstream mirror '{rel}' is forbidden.")


def scan_portfolio_health(portfolio_root: Optional[Path] = None) -> Dict[str, Any]:
    """Audit on-disk presence, git metadata, and quarantine boundaries across all 18 sibling repositories."""
    root = resolve_portfolio_root(portfolio_root)
    entries: List[Dict[str, Any]] = []
    present_count = 0
    lean_suite_count = 0

    for spec in PORTFOLIO_SPECS:
        repo_dir = root / spec.name
        exists = repo_dir.is_dir()
        has_git = (repo_dir / ".git").exists()
        head_short = None
        if exists and has_git:
            try:
                proc = subprocess.run(
                    ["git", "-C", str(repo_dir), "rev-parse", "--short", "HEAD"],
                    capture_output=True,
                    text=True,
                    timeout=5,
                )
                if proc.returncode == 0:
                    head_short = proc.stdout.strip()
                else:
                    head_short = "git_ownership_guarded"
            except Exception:
                head_short = "git_probe_unavailable"
        lean_ok = bool(spec.has_lean4 and spec.lean_subdir and (repo_dir / spec.lean_subdir).is_dir())
        if exists:
            present_count += 1
        if lean_ok:
            lean_suite_count += 1
        entries.append(
            {
                **asdict(spec),
                "exists": exists,
                "has_git": has_git,
                "head_short": head_short,
                "lean_dir_present": lean_ok,
            }
        )

    quarantined = [name for name in QUARANTINED_DUPLICATE_DIRS if (root / name).exists()]
    return {
        "total_registered_repos": len(PORTFOLIO_SPECS),
        "present_repos": present_count,
        "lean4_suites_present": lean_suite_count,
        "quarantined_duplicate_dirs_detected": quarantined,
        "forbidden_secret_dirs_configured": list(FORBIDDEN_SECRET_STATE_RELPATHS),
        "sealed_vault_dirs_configured": list(SEALED_VAULT_RELPATHS),
        "repositories": entries,
    }
