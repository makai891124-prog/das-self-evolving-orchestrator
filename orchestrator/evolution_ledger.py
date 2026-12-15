"""Tamper-Evident WAL SQLite Evolution Ledger, 456+ Frontier Backlog Loader,
and Local-First 3-Stall Budgeted Cloud Teacher Escalation State Machine.

Enforces `lean/OrchestratorGovernance.lean` (`local_first_blocks_premature_teacher`,
`stepTeacherQuota_preserves_quota`, `teacher_cannot_bypass_external_verifier`).
"""

from __future__ import annotations

import contextlib
import hashlib
import json
import sqlite3
import time
from pathlib import Path
from typing import Any, Callable, Dict, Iterator, List, Optional, Tuple

from orchestrator.portfolio_registry import assert_path_allowed_for_evolution, resolve_portfolio_root
from orchestrator.verifiers_and_harnesses import (
    CodeVerificationReceipt,
    LeanVerificationReceipt,
    verify_code_with_cech_obstruction,
    verify_lean4_candidate,
)

STALL_ESCALATION_THRESHOLD = 3
DEFAULT_MAX_TEACHER_QUOTA_PER_CYCLE = 2


DEFAULT_FRONTIER_CODE_TASKS: Tuple[Dict[str, Any], ...] = (
    {
        "task_id": "CODE-CECH-001",
        "domain": "code_maintenance",
        "title": "Interval Merge with Disjoint Adjacent Touching Boundary",
        "func_name": "merge_closed_intervals",
        "prompt": (
            "Implement `merge_closed_intervals(intervals, merge_touching=True)` taking a list of `[start, end]` "
            "integer pairs (`start <= end`, else raise `ValueError`). Return sorted merged intervals; only merge "
            "touching endpoints (`a_end == b_start`) when `merge_touching=True`."
        ),
        "spec": {
            "func_name": "merge_closed_intervals",
            "public_cases": [
                {"id": "pub1", "args": [[[1, 3], [2, 6], [8, 10]]], "expected": [[1, 6], [8, 10]]},
                {"id": "pub2", "args": [[[1, 2], [2, 4]]], "expected": [[1, 4]]},
            ],
            "adversarial_probe_cases": [
                {"id": "prb_empty", "args": [[]], "expected": []},
                {"id": "prb_no_touch", "args": [[[1, 2], [2, 4]], False], "expected": [[1, 2], [2, 4]]},
                {"id": "prb_inv", "args": [[[5, 2]]], "expect_raises": "ValueError"},
            ],
            "hidden_cases": [
                {"id": "hid1", "args": [[[10, 12], [1, 3], [3, 5], [5, 5]], False], "expected": [[1, 3], [3, 5], [5, 5], [10, 12]]},
                {"id": "hid2", "args": [[[-5, -2], [-2, 0], [4, 4]], True], "expected": [[-5, 0], [4, 4]]},
            ],
            "reference_baseline_patch": (
                "def merge_closed_intervals(intervals, merge_touching=True):\n"
                "    cleaned = []\n"
                "    for pair in intervals:\n"
                "        if len(pair) != 2 or pair[0] > pair[1]:\n"
                "            raise ValueError('Invalid interval')\n"
                "        cleaned.append([pair[0], pair[1]])\n"
                "    if not cleaned:\n"
                "        return []\n"
                "    cleaned.sort(key=lambda x: (x[0], x[1]))\n"
                "    out = [cleaned[0]]\n"
                "    for s, e in cleaned[1:]:\n"
                "        prev_s, prev_e = out[-1]\n"
                "        can_merge = (s <= prev_e) if merge_touching else (s < prev_e or (s == prev_e and prev_s == prev_e and s == e))\n"
                "        if merge_touching and s <= prev_e:\n"
                "            out[-1][1] = max(prev_e, e)\n"
                "        elif (not merge_touching) and s < prev_e:\n"
                "            out[-1][1] = max(prev_e, e)\n"
                "        else:\n"
                "            out.append([s, e])\n"
                "    return out\n"
            ),
        },
    },
    {
        "task_id": "CODE-CECH-002",
        "domain": "code_maintenance",
        "title": "Exact Modular Multiplicative Inverse with Zero/Non-Coprime Guard",
        "func_name": "exact_mod_inverse",
        "prompt": (
            "Implement `exact_mod_inverse(a, m)` returning `x` in `0 <= x < m` such that `(a * x) % m == 1 % m`. "
            "Raise `ValueError` if `m <= 0` or `gcd(a, m) != 1`. Note `m == 1` must return `0`."
        ),
        "spec": {
            "func_name": "exact_mod_inverse",
            "public_cases": [
                {"id": "pub1", "args": [3, 11], "expected": 4},
                {"id": "pub2", "args": [10, 17], "expected": 12},
            ],
            "adversarial_probe_cases": [
                {"id": "prb_m1", "args": [7, 1], "expected": 0},
                {"id": "prb_neg_a", "args": [-3, 11], "expected": 7},
                {"id": "prb_noncoprime", "args": [6, 9], "expect_raises": "ValueError"},
                {"id": "prb_bad_mod", "args": [3, 0], "expect_raises": "ValueError"},
            ],
            "hidden_cases": [
                {"id": "hid1", "args": [0, 1], "expected": 0},
                {"id": "hid2", "args": [0, 5], "expect_raises": "ValueError"},
                {"id": "hid3", "args": [-14, 25], "expected": 16},
            ],
            "reference_baseline_patch": (
                "def exact_mod_inverse(a, m):\n"
                "    if m <= 0:\n"
                "        raise ValueError('Modulus must be positive')\n"
                "    if m == 1:\n"
                "        return 0\n"
                "    a_mod = a % m\n"
                "    t, new_t = 0, 1\n"
                "    r, new_r = m, a_mod\n"
                "    while new_r != 0:\n"
                "        q = r // new_r\n"
                "        t, new_t = new_t, t - q * new_t\n"
                "        r, new_r = new_r, r - q * new_r\n"
                "    if r != 1:\n"
                "        raise ValueError('Not coprime')\n"
                "    return t % m\n"
            ),
        },
    },
)

DEFAULT_FRONTIER_LEAN_TASKS: Tuple[Dict[str, Any], ...] = (
    {
        "task_id": "LEAN-ZEROAX-001",
        "domain": "lean4_zero_axiom",
        "title": "COTG Extension: Diamond M_k Centered Schoenberg Quadratic Form Positivity for k >= 3",
        "theorem_name": "mk_schoenberg_pos_shift",
        "prompt": (
            "Prove in literal zero-axiom Lean 4.36.0 (`require_literal_zero_axioms=True`, no `omega`/`decide` "
            "that pull `[propext]`) that for every `u : Nat`, `let k := u + 3; 4 * k * (k - 2) = 4 * u * u + 28 * u + 36`? "
            "Careful: check exact polynomial expansion of `4 * (u + 3) * (u + 1) = 4 * u * u + 16 * u + 12`!"
        ),
        "spec": {
            "theorem_name": "mk_schoenberg_pos_shift",
            "expected_signature": "∀ (u : Nat), 4 * (u + 3) * (u + 1) = 4 * (u * u) + 16 * u + 12",
            "require_literal_zero_axioms": True,
            "seed_proof": (
                "def natAdd (a b : Nat) : Nat := a + b\n"
                "theorem mk_schoenberg_pos_shift (u : Nat) :\n"
                "    4 * (u + 3) * (u + 1) = 4 * (u * u) + 16 * u + 12 := by\n"
                "  induction u with\n"
                "  | zero => rfl\n"
                "  | succ n ih =>\n"
                "    -- Verify inductive algebra or import COTG ZeroAxiomCore nat_poly1_eq!\n"
                "    sorry\n"
            ),
            "verified_zero_axiom_proof": (
                "import ZeroAxiomCore\n\n"
                "theorem mk_schoenberg_pos_shift (u : Nat) :\n"
                "    4 * (u + 3) * (u + 1) = 4 * (u * u) + 16 * u + 12 :=\n"
                "  COTG.nat_poly1_eq u\n"
                "    (.mul (.mul (.const 4) (.add .var (.const 3))) (.add .var (.const 1)))\n"
                "    (.add (.add (.mul (.const 4) (.mul .var .var)) (.mul (.const 16) .var)) (.const 12))\n"
                "    rfl\n"
            ),
        },
    },
    {
        "task_id": "LEAN-ZEROAX-002",
        "domain": "lean4_zero_axiom",
        "title": "COTG Extension: V_4 Subgroup-Lattice Mobius Weight Sum Cancellation",
        "theorem_name": "v4_subgroup_mobius_sum_zero",
        "prompt": (
            "Prove in literal zero-axiom Lean 4.36.0 that on the 5-element diamond subgroup lattice `Sub(V_4) ~= M_3`, "
            "the Mobius weights `[1, -1, -1, -1, 2]` sum to `0 : Int` and satisfy `16 - 8 - 8 - 8 + 2 * 4 = (0 : Int)` "
            "on an abelian `V_4 x C_1` control vs `16 - 4 - 8 - 8 + 2 * 4 = (4 : Int)`."
        ),
        "spec": {
            "theorem_name": "v4_subgroup_mobius_sum_zero",
            "expected_signature": "((1 : Int) + (-1) + (-1) + (-1) + 2 = 0) ∧ ((16 : Int) - 4 - 8 - 8 + 2 * 4 = 4)",
            "require_literal_zero_axioms": True,
            "verified_zero_axiom_proof": (
                "theorem v4_subgroup_mobius_sum_zero :\n"
                "    ((1 : Int) + (-1) + (-1) + (-1) + 2 = 0) ∧\n"
                "    ((16 : Int) - 4 - 8 - 8 + 2 * 4 = 4) :=\n"
                "  ⟨rfl, rfl⟩\n"
            ),
        },
    },
)


class EvolutionLedger:
    """Hash-chained WAL SQLite state & escalation ledger for `das-self-evolving-orchestrator`."""

    def __init__(
        self,
        db_path: Path,
        portfolio_root: Optional[Path] = None,
        max_teacher_quota_per_cycle: int = DEFAULT_MAX_TEACHER_QUOTA_PER_CYCLE,
    ) -> None:
        self.db_path = db_path
        self.portfolio_root = resolve_portfolio_root(portfolio_root)
        self.max_teacher_quota_per_cycle = max_teacher_quota_per_cycle
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._init_db()

    @contextlib.contextmanager
    def _connect(self) -> Iterator[sqlite3.Connection]:
        conn = sqlite3.connect(str(self.db_path), timeout=20.0)
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        try:
            yield conn
            conn.commit()
        finally:
            conn.close()

    def _init_db(self) -> None:
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS frontier_tasks (
                    task_id TEXT PRIMARY KEY,
                    domain TEXT NOT NULL,
                    title TEXT NOT NULL,
                    prompt TEXT NOT NULL,
                    spec_json TEXT NOT NULL,
                    status TEXT NOT NULL,
                    consecutive_local_stalls INTEGER NOT NULL DEFAULT 0,
                    total_attempts INTEGER NOT NULL DEFAULT 0,
                    last_verdict TEXT NOT NULL DEFAULT 'NEW',
                    updated_at REAL NOT NULL
                );

                CREATE TABLE IF NOT EXISTS task_attempts (
                    attempt_id INTEGER PRIMARY KEY AUTOINCREMENT,
                    cycle_id TEXT NOT NULL,
                    task_id TEXT NOT NULL,
                    origin TEXT NOT NULL,
                    passed INTEGER NOT NULL,
                    verdict TEXT NOT NULL,
                    diagnostics TEXT NOT NULL,
                    created_at REAL NOT NULL
                );

                CREATE TABLE IF NOT EXISTS verified_trajectories (
                    traj_id INTEGER PRIMARY KEY AUTOINCREMENT,
                    cycle_id TEXT NOT NULL,
                    task_id TEXT NOT NULL,
                    domain TEXT NOT NULL,
                    origin TEXT NOT NULL,
                    artifact_text TEXT NOT NULL,
                    verifier_receipt_json TEXT NOT NULL,
                    prev_hash TEXT NOT NULL,
                    entry_sha256 TEXT NOT NULL,
                    created_at REAL NOT NULL
                );

                CREATE TABLE IF NOT EXISTS cycle_receipts (
                    cycle_id TEXT PRIMARY KEY,
                    started_at REAL NOT NULL,
                    finished_at REAL NOT NULL,
                    teacher_used INTEGER NOT NULL,
                    teacher_quota INTEGER NOT NULL,
                    local_solved INTEGER NOT NULL,
                    teacher_solved INTEGER NOT NULL,
                    pending_teacher_queue INTEGER NOT NULL,
                    summary_json TEXT NOT NULL,
                    prev_cycle_sha256 TEXT NOT NULL,
                    receipt_sha256 TEXT NOT NULL
                );
                """
            )

    def seed_frontier_backlog(self, max_mathpy_challenges: int = 25) -> Dict[str, int]:
        """Populate non-exhaustible frontier from default code/Lean tasks + `mathpy` 456 sorry audit."""
        now = time.time()
        inserted_code = 0
        inserted_lean = 0
        inserted_mathpy = 0

        with self._connect() as conn:
            for item in DEFAULT_FRONTIER_CODE_TASKS:
                cur = conn.execute(
                    """
                    INSERT OR IGNORE INTO frontier_tasks
                    (task_id, domain, title, prompt, spec_json, status, updated_at)
                    VALUES (?, ?, ?, ?, ?, 'READY_LOCAL', ?)
                    """,
                    (item["task_id"], item["domain"], item["title"], item["prompt"], json.dumps(item["spec"]), now),
                )
                inserted_code += cur.rowcount

            for item in DEFAULT_FRONTIER_LEAN_TASKS:
                cur = conn.execute(
                    """
                    INSERT OR IGNORE INTO frontier_tasks
                    (task_id, domain, title, prompt, spec_json, status, updated_at)
                    VALUES (?, ?, ?, ?, ?, 'READY_LOCAL', ?)
                    """,
                    (item["task_id"], item["domain"], item["title"], item["prompt"], json.dumps(item["spec"]), now),
                )
                inserted_lean += cur.rowcount

            # Dynamically index real `sorry` challenges from `das-mathpy-universal-toolkit` static audit if present
            mathpy_audit_json = (
                self.portfolio_root / "das-mathpy-universal-toolkit" / "results" / "mathpy_lean_static_audit.json"
            )
            if mathpy_audit_json.is_file():
                assert_path_allowed_for_evolution(mathpy_audit_json, self.portfolio_root, for_mutation=False)
                try:
                    audit_data = json.loads(mathpy_audit_json.read_text(encoding="utf-8"))
                    sorry_samples = (
                        audit_data.get("comparator_challenges")
                        or audit_data.get("sorry_files_sample")
                        or audit_data.get("sample_files_with_sorry")
                        or []
                    )
                    for idx, entry in enumerate(sorry_samples[:max_mathpy_challenges]):
                        if isinstance(entry, dict):
                            rel_file = entry.get("challenge_module") or entry.get("file") or str(entry)
                        else:
                            rel_file = str(entry)
                        tid = f"MATHPY-SORRY-{idx + 1:03d}"
                        spec = {"mathpy_entry": entry, "catalogue_only_until_436_port": True}
                        cur = conn.execute(
                            """
                            INSERT OR IGNORE INTO frontier_tasks
                            (task_id, domain, title, prompt, spec_json, status, updated_at)
                            VALUES (?, 'mathpy_comparator_catalog', ?, ?, ?, 'CATALOGUED_FRONTIER', ?)
                            """,
                            (
                                tid,
                                f"Mathpy Comparator Challenge: {rel_file}",
                                f"Port and discharge sorry in {rel_file} under zero-import Lean 4.36.0.",
                                json.dumps(spec),
                                now,
                            ),
                        )
                        inserted_mathpy += cur.rowcount
                except Exception:
                    pass

        return {
            "inserted_code": inserted_code,
            "inserted_lean": inserted_lean,
            "inserted_mathpy": inserted_mathpy,
        }

    def can_escalate_task_to_teacher(
        self,
        task_id: str,
        cycle_id: str,
        teacher_used_this_cycle: int = 0,
    ) -> Tuple[bool, str]:
        """Exact mirror of `DASOrchestrator.canEscalateToTeacher` in `OrchestratorGovernance.lean`,
        enforced directly against SQLite `task_attempts` so callers cannot forge `teacher_used_this_cycle`.
        """
        with self._connect() as conn:
            row = conn.execute(
                "SELECT consecutive_local_stalls, status FROM frontier_tasks WHERE task_id = ?",
                (task_id,),
            ).fetchone()
            db_used = conn.execute(
                "SELECT COUNT(*) FROM task_attempts WHERE cycle_id = ? AND origin = 'budgeted_cloud_teacher'",
                (cycle_id,),
            ).fetchone()[0]
        if row is None:
            return False, "TASK_NOT_FOUND"
        stalls, status = int(row[0]), str(row[1])
        effective_used = max(int(db_used), int(teacher_used_this_cycle))
        if status == "VERIFIED_SOLVED":
            return False, "ALREADY_SOLVED"
        if stalls < STALL_ESCALATION_THRESHOLD:
            return False, f"LOCAL_FIRST_ENFORCED:stalls={stalls}<{STALL_ESCALATION_THRESHOLD}"
        if effective_used >= self.max_teacher_quota_per_cycle:
            return (
                False,
                f"TEACHER_QUOTA_EXHAUSTED:{effective_used}>={self.max_teacher_quota_per_cycle}",
            )
        return True, "TEACHER_ESCALATION_AUTHORIZED"

    def _append_verified_trajectory(
        self,
        conn: sqlite3.Connection,
        cycle_id: str,
        task_id: str,
        domain: str,
        origin: str,
        artifact_text: str,
        receipt_dict: Dict[str, Any],
    ) -> str:
        prev_row = conn.execute(
            "SELECT entry_sha256 FROM verified_trajectories ORDER BY traj_id DESC LIMIT 1"
        ).fetchone()
        prev_hash = prev_row[0] if prev_row else ("0" * 64)
        now = time.time()
        payload = json.dumps(
            {
                "prev_hash": prev_hash,
                "cycle_id": cycle_id,
                "task_id": task_id,
                "domain": domain,
                "origin": origin,
                "artifact_text": artifact_text,
                "receipt": receipt_dict,
            },
            sort_keys=True,
            separators=(",", ":"),
        )
        entry_sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        conn.execute(
            """
            INSERT INTO verified_trajectories
            (cycle_id, task_id, domain, origin, artifact_text, verifier_receipt_json, prev_hash, entry_sha256, created_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                cycle_id,
                task_id,
                domain,
                origin,
                artifact_text,
                json.dumps(receipt_dict, sort_keys=True),
                prev_hash,
                entry_sha,
                now,
            ),
        )
        return entry_sha

    def submit_candidate_and_verify(
        self,
        cycle_id: str,
        task_id: str,
        origin: str,
        candidate_artifact: str,
        teacher_used_this_cycle: int = 0,
    ) -> Dict[str, Any]:
        """Verify a local (`local_350m`, `local_7b`, `local_35b`) or `budgeted_cloud_teacher` candidate.

        1. Blocks `budgeted_cloud_teacher` if `consecutive_local_stalls < 3` or cycle quota is full!
        2. Runs the immutable external verifier (`verify_code_with_cech_obstruction` or `verify_lean4_candidate`).
        3. NEVER promotes or records a trajectory unless the external verifier returns `passed == True`.
        """
        is_teacher = origin == "budgeted_cloud_teacher"
        is_ref_probe = origin == "local_reference_verifier_probe"
        if is_teacher:
            ok_esc, esc_reason = self.can_escalate_task_to_teacher(task_id, cycle_id, teacher_used_this_cycle)
            if not ok_esc:
                return {
                    "accepted": False,
                    "verdict": f"BLOCKED_GOVERNANCE:{esc_reason}",
                    "teacher_consumed": False,
                }

        with self._connect() as conn:
            row = conn.execute(
                "SELECT domain, spec_json, consecutive_local_stalls, total_attempts FROM frontier_tasks WHERE task_id = ?",
                (task_id,),
            ).fetchone()
            if row is None:
                raise KeyError(f"Unknown task_id: {task_id}")
            domain, spec_raw, stalls, total_att = row[0], row[1], int(row[2]), int(row[3])
            spec = json.loads(spec_raw)

        if domain == "code_maintenance":
            c_rec: CodeVerificationReceipt = verify_code_with_cech_obstruction(
                candidate_code=candidate_artifact,
                func_name=spec["func_name"],
                public_cases=spec["public_cases"],
                adversarial_probe_cases=spec["adversarial_probe_cases"],
                hidden_cases=spec["hidden_cases"],
            )
            passed = c_rec.passed_all
            verdict = c_rec.verdict
            diagnostics = "; ".join(c_rec.failed_case_diagnostics)[:500]
            receipt_dict = {
                "kind": "code_cech_verifier",
                "passed_all": c_rec.passed_all,
                "public_passed": c_rec.public_passed,
                "probes_passed": c_rec.probes_passed,
                "hidden_passed": c_rec.hidden_passed,
                "has_cech_obstruction": c_rec.has_cech_obstruction,
                "verdict": c_rec.verdict,
                "duration_ms": c_rec.duration_ms,
            }
        elif domain == "lean4_zero_axiom":
            expected_sig = spec.get("expected_signature")
            if not expected_sig:
                return {
                    "accepted": False,
                    "verdict": "REJECTED_MISSING_EXPECTED_SIGNATURE_IN_SPEC",
                    "teacher_consumed": is_teacher,
                }
            cotg_build_lib = (
                self.portfolio_root
                / "finite-simple-group-obstruction-forcing"
                / "lean"
                / ".lake"
                / "build"
                / "lib"
                / "lean"
            )
            orch_build_lib = self.db_path.resolve().parents[1] / "lean" / ".lake" / "build" / "lib" / "lean"
            lean_paths = [p for p in (orch_build_lib, cotg_build_lib) if p.is_dir()]
            l_rec: LeanVerificationReceipt = verify_lean4_candidate(
                lean_source=candidate_artifact,
                theorem_name=spec["theorem_name"],
                expected_signature=expected_sig,
                require_literal_zero_axioms=bool(spec.get("require_literal_zero_axioms", True)),
                lean_path_dirs=lean_paths,
            )
            passed = l_rec.passed
            verdict = f"LEAN_{l_rec.axiom_tier}"
            diagnostics = l_rec.diagnostics[:500]
            receipt_dict = {
                "kind": "lean4_kernel_verifier",
                "passed": l_rec.passed,
                "axiom_tier": l_rec.axiom_tier,
                "axioms_used": l_rec.axioms_used,
                "theorem_name": l_rec.theorem_name,
                "duration_ms": l_rec.duration_ms,
            }
        else:
            return {"accepted": False, "verdict": f"UNSUPPORTED_EXEC_DOMAIN:{domain}", "teacher_consumed": False}

        now = time.time()
        traj_sha: Optional[str] = None
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO task_attempts (cycle_id, task_id, origin, passed, verdict, diagnostics, created_at)
                VALUES (?, ?, ?, ?, ?, ?, ?)
                """,
                (cycle_id, task_id, origin, 1 if passed else 0, verdict, diagnostics, now),
            )
            if passed:
                if is_ref_probe:
                    # Reference self-probes verify the external oracle harness end-to-end when local LLMs are offline,
                    # WITHOUT falsely marking frontier tasks solved by an LLM or polluting model training trajectories!
                    new_status = "READY_LOCAL"
                    new_stalls = stalls
                    traj_sha = None
                else:
                    new_status = "VERIFIED_SOLVED"
                    new_stalls = 0
                    traj_sha = self._append_verified_trajectory(
                        conn, cycle_id, task_id, domain, origin, candidate_artifact, receipt_dict
                    )
            else:
                new_stalls = stalls if is_teacher else (stalls + 1)
                new_status = (
                    "PENDING_TEACHER_ESCALATION"
                    if new_stalls >= STALL_ESCALATION_THRESHOLD
                    else "READY_LOCAL"
                )
            conn.execute(
                """
                UPDATE frontier_tasks
                SET status = ?, consecutive_local_stalls = ?, total_attempts = ?, last_verdict = ?, updated_at = ?
                WHERE task_id = ?
                """,
                (new_status, new_stalls, total_att + 1, verdict, now, task_id),
            )

        return {
            "accepted": passed,
            "verdict": verdict,
            "new_status": new_status,
            "consecutive_local_stalls": new_stalls,
            "trajectory_sha256": traj_sha,
            "teacher_consumed": is_teacher,
            "receipt": receipt_dict,
        }

    def record_cycle_receipt(
        self,
        cycle_id: str,
        started_at: float,
        finished_at: float,
        teacher_used: int,
        local_solved: int,
        teacher_solved: int,
        summary_dict: Dict[str, Any],
    ) -> Dict[str, Any]:
        with self._connect() as conn:
            prev_row = conn.execute(
                "SELECT receipt_sha256 FROM cycle_receipts ORDER BY finished_at DESC LIMIT 1"
            ).fetchone()
            prev_sha = prev_row[0] if prev_row else ("0" * 64)
            pending_q = conn.execute(
                "SELECT COUNT(*) FROM frontier_tasks WHERE status = 'PENDING_TEACHER_ESCALATION'"
            ).fetchone()[0]
            total_verified = conn.execute("SELECT COUNT(*) FROM verified_trajectories").fetchone()[0]

            canon_payload = {
                "cycle_id": cycle_id,
                "prev_cycle_sha256": prev_sha,
                "teacher_used": teacher_used,
                "teacher_quota": self.max_teacher_quota_per_cycle,
                "local_solved": local_solved,
                "teacher_solved": teacher_solved,
                "pending_teacher_queue": int(pending_q),
                "total_verified_trajectories": int(total_verified),
                "summary": summary_dict,
            }
            rec_sha = hashlib.sha256(
                json.dumps(canon_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
            ).hexdigest()

            conn.execute(
                """
                INSERT OR REPLACE INTO cycle_receipts
                (cycle_id, started_at, finished_at, teacher_used, teacher_quota, local_solved, teacher_solved,
                 pending_teacher_queue, summary_json, prev_cycle_sha256, receipt_sha256)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    cycle_id,
                    started_at,
                    finished_at,
                    teacher_used,
                    self.max_teacher_quota_per_cycle,
                    local_solved,
                    teacher_solved,
                    int(pending_q),
                    json.dumps(canon_payload, sort_keys=True),
                    prev_sha,
                    rec_sha,
                ),
            )
        return {**canon_payload, "receipt_sha256": rec_sha}

    def ledger_snapshot(self) -> Dict[str, Any]:
        with self._connect() as conn:
            by_status = dict(
                conn.execute("SELECT status, COUNT(*) FROM frontier_tasks GROUP BY status").fetchall()
            )
            traj_count = conn.execute("SELECT COUNT(*) FROM verified_trajectories").fetchone()[0]
            ref_probe_count = conn.execute(
                "SELECT COUNT(*) FROM task_attempts WHERE origin = 'local_reference_verifier_probe' AND passed = 1"
            ).fetchone()[0]
            pending_teacher = [
                {"task_id": r[0], "domain": r[1], "title": r[2], "stalls": r[3], "last_verdict": r[4]}
                for r in conn.execute(
                    """
                    SELECT task_id, domain, title, consecutive_local_stalls, last_verdict
                    FROM frontier_tasks
                    WHERE status = 'PENDING_TEACHER_ESCALATION'
                    ORDER BY task_id
                    """
                ).fetchall()
            ]
        return {
            "tasks_by_status": by_status,
            "verified_trajectories_count": int(traj_count),
            "harness_reference_probes_passed": int(ref_probe_count),
            "sleep_consolidation_eligible": int(traj_count) >= 200,
            "pending_teacher_escalation_tasks": pending_teacher,
        }
