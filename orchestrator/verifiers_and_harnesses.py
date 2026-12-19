"""Non-Self-Graded External Truth Oracles for Code (Čech Obstruction + Isolated Subprocess)
and Formal Mathematics (Lean 4.36.0 Kernel + Literal Zero-Axiom `[]` Classifier).
"""

from __future__ import annotations

import ast
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


FORBIDDEN_PYTHON_IMPORTS = {
    "os",
    "sys",
    "subprocess",
    "socket",
    "shutil",
    "ctypes",
    "multiprocessing",
    "threading",
    "urllib",
    "http",
    "ftplib",
    "pathlib",
    "importlib",
    "inspect",
    "builtins",
    "gc",
}

FORBIDDEN_PYTHON_CALLS = {
    "eval",
    "exec",
    "compile",
    "open",
    "__import__",
    "input",
    "breakpoint",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "dir",
    "type",
    "object",
    "super",
    "memoryview",
}

FORBIDDEN_LEAN_TOKENS_RX = re.compile(
    r"\b(sorry|sorryAx|admit|native_decide|implemented_by|extern|run_cmd|elab|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix)\b"
    r"|#[A-Za-z_]+"
    r"|^\s*(axiom|opaque|unsafe|partial|local)\b",
    re.MULTILINE,
)


@dataclass(frozen=True)
class CodeVerificationReceipt:
    passed_all: bool
    public_passed: bool
    probes_passed: bool
    hidden_passed: bool
    has_cech_obstruction: bool
    verdict: str
    failed_case_diagnostics: List[str]
    duration_ms: float


@dataclass(frozen=True)
class LeanVerificationReceipt:
    passed: bool
    axiom_tier: str  # "LITERAL_ZERO_AXIOM" | "STANDARD_AXIOMS" | "REJECTED"
    axioms_used: List[str]
    theorem_name: str
    diagnostics: str
    duration_ms: float


def static_python_safety_check(code: str) -> Tuple[bool, str]:
    try:
        tree = ast.parse(code)
    except SyntaxError as exc:
        return False, f"SyntaxError: {exc}"
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_PYTHON_IMPORTS:
                    return False, f"Forbidden import: {root_mod}"
        elif isinstance(node, ast.ImportFrom):
            root_mod = (node.module or "").split(".")[0]
            if root_mod in FORBIDDEN_PYTHON_IMPORTS:
                return False, f"Forbidden import-from: {root_mod}"
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_PYTHON_CALLS:
                return False, f"Forbidden builtin call: {node.func.id}"
        elif isinstance(node, ast.Attribute) and node.attr.startswith("__"):
            return False, f"Forbidden dunder attribute access: {node.attr}"
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("__"):
            return False, f"Forbidden dunder method definition: {node.name}"
        elif isinstance(node, ast.Name) and node.id.startswith("__"):
            return False, f"Forbidden dunder identifier: {node.id}"
    return True, "OK"


def _grade_outcomes_in_parent(
    cases: List[Dict[str, Any]],
    outcomes: List[Dict[str, Any]],
) -> Tuple[bool, List[str]]:
    if len(outcomes) != len(cases):
        return False, [f"outcome_count_mismatch:{len(outcomes)}!={len(cases)}"]
    ok_all = True
    errs: List[str] = []
    for c, out in zip(cases, outcomes):
        cid = c.get("id", "?")
        exp_exc = c.get("expect_raises")
        kind = out.get("kind")
        if kind == "val":
            got = out.get("val")
            if exp_exc:
                ok_all = False
                errs.append(f"{cid}: expected {exp_exc}, got {got!r}")
            elif got != c.get("expected"):
                ok_all = False
                errs.append(f"{cid}: expected {c.get('expected')!r}, got {got!r}")
        elif kind == "exc":
            exc_name = out.get("exc", "Exception")
            if exp_exc and exc_name == exp_exc:
                continue
            ok_all = False
            errs.append(f"{cid}: raised {exc_name}: {out.get('msg', '')}")
        else:
            ok_all = False
            errs.append(f"{cid}: malformed_outcome")
    return ok_all, errs


def verify_code_with_cech_obstruction(
    candidate_code: str,
    func_name: str,
    public_cases: List[Dict[str, Any]],
    adversarial_probe_cases: List[Dict[str, Any]],
    hidden_cases: List[Dict[str, Any]],
    timeout_seconds: float = 8.0,
) -> CodeVerificationReceipt:
    """Execute `candidate_code` in an isolated `-I -B` temporary subprocess across 3 charts:
    `public_cases`, `adversarial_probe_cases`, and `hidden_cases`.

    Security Guarantee: Expected answers (`expected` / `expect_raises`) for ALL charts —
    especially `hidden_cases` — are stripped before entering the child subprocess and are
    graded exclusively inside the trusted parent process!
    """
    t0 = time.perf_counter()
    safe_ok, safe_msg = static_python_safety_check(candidate_code)
    if not safe_ok:
        return CodeVerificationReceipt(
            passed_all=False,
            public_passed=False,
            probes_passed=False,
            hidden_passed=False,
            has_cech_obstruction=False,
            verdict=f"REJECTED_AST_FIREWALL:{safe_msg}",
            failed_case_diagnostics=[safe_msg],
            duration_ms=round((time.perf_counter() - t0) * 1000.0, 2),
        )

    marker = f"__DAS_RESULT_{secrets.token_hex(16)}__"
    harness = """
import json, sys

cand_src = sys.stdin.read()
payload = json.loads(sys.argv[1])
marker = payload["marker"]
ns = {}
try:
    exec(compile(cand_src, "<candidate>", "exec"), ns, ns)
except BaseException as exc:
    print(marker + json.dumps({"fatal": f"ImportExecError:{exc.__class__.__name__}"}))
    sys.exit(0)

fn = ns.get(payload["func_name"])
if not callable(fn):
    print(marker + json.dumps({"fatal": f"Missing callable {payload['func_name']}"}))
    sys.exit(0)

def eval_inputs(cases):
    outs = []
    for c in cases:
        args = c.get("args", [])
        kwargs = c.get("kwargs", {})
        try:
            got = fn(*args, **kwargs)
            json.dumps(got)
            outs.append({"kind": "val", "val": got})
        except BaseException as exc:
            outs.append({"kind": "exc", "exc": exc.__class__.__name__, "msg": str(exc)[:120]})
    return outs

res_obj = {
    "pub_out": eval_inputs(payload["public_in"]),
    "prb_out": eval_inputs(payload["probes_in"]),
    "hid_out": eval_inputs(payload["hidden_in"]),
}
print(marker + json.dumps(res_obj))
"""
    def _inputs_only(cases: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
        return [{"id": c.get("id", "?"), "args": c.get("args", []), "kwargs": c.get("kwargs", {})} for c in cases]

    payload_str = json.dumps(
        {
            "marker": marker,
            "func_name": func_name,
            "public_in": _inputs_only(public_cases),
            "probes_in": _inputs_only(adversarial_probe_cases),
            "hidden_in": _inputs_only(hidden_cases),
        }
    )
    with tempfile.TemporaryDirectory(prefix="das_code_verify_") as tmp_dir:
        runner_file = Path(tmp_dir) / "_runner.py"
        runner_file.write_text(harness, encoding="utf-8")
        try:
            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(runner_file), payload_str],
                input=candidate_code,
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                cwd=tmp_dir,
            )
        except subprocess.TimeoutExpired:
            return CodeVerificationReceipt(
                passed_all=False,
                public_passed=False,
                probes_passed=False,
                hidden_passed=False,
                has_cech_obstruction=False,
                verdict="REJECTED_TIMEOUT",
                failed_case_diagnostics=[f"Timeout > {timeout_seconds}s"],
                duration_ms=round((time.perf_counter() - t0) * 1000.0, 2),
            )

    dt = round((time.perf_counter() - t0) * 1000.0, 2)
    tagged_lines = [ln[len(marker) :] for ln in (proc.stdout or "").splitlines() if ln.startswith(marker)]
    if proc.returncode != 0 or not tagged_lines:
        return CodeVerificationReceipt(
            passed_all=False,
            public_passed=False,
            probes_passed=False,
            hidden_passed=False,
            has_cech_obstruction=False,
            verdict="REJECTED_RUNTIME_CRASH",
            failed_case_diagnostics=[f"Subprocess failed without valid verification marker (rc={proc.returncode})"],
            duration_ms=dt,
        )

    try:
        res = json.loads(tagged_lines[-1])
    except json.JSONDecodeError:
        return CodeVerificationReceipt(
            passed_all=False,
            public_passed=False,
            probes_passed=False,
            hidden_passed=False,
            has_cech_obstruction=False,
            verdict="REJECTED_MALFORMED_OUTPUT",
            failed_case_diagnostics=["Malformed runner JSON payload"],
            duration_ms=dt,
        )

    if "fatal" in res:
        return CodeVerificationReceipt(
            passed_all=False,
            public_passed=False,
            probes_passed=False,
            hidden_passed=False,
            has_cech_obstruction=False,
            verdict="REJECTED_MISSING_ENTRYPOINT",
            failed_case_diagnostics=[str(res["fatal"])[:200]],
            duration_ms=dt,
        )

    pub_ok, pub_e = _grade_outcomes_in_parent(public_cases, res.get("pub_out", []))
    prb_ok, prb_e = _grade_outcomes_in_parent(adversarial_probe_cases, res.get("prb_out", []))
    hid_ok, hid_e = _grade_outcomes_in_parent(hidden_cases, res.get("hid_out", []))
    cech_obs = pub_ok and (not prb_ok)
    all_ok = pub_ok and prb_ok and hid_ok
    safe_diags = list(pub_e) + list(prb_e)
    if pub_ok and prb_ok and (not hid_ok):
        safe_diags.append(f"hidden_holdout_failed:{len(hid_e)}_cases_redacted")

    if all_ok:
        verdict = "CERTIFIED_GLOBAL_DESCENT"
    elif cech_obs:
        verdict = "CECH_OBSTRUCTION_ESCALATE"
    else:
        verdict = "REJECTED_FAILED_CHECKS"

    return CodeVerificationReceipt(
        passed_all=all_ok,
        public_passed=pub_ok,
        probes_passed=prb_ok,
        hidden_passed=hid_ok,
        has_cech_obstruction=cech_obs,
        verdict=verdict,
        failed_case_diagnostics=safe_diags,
        duration_ms=dt,
    )


def resolve_lean436_executable() -> Optional[Path]:
    elan_home = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin"
    cand = elan_home / ("lean.exe" if os.name == "nt" else "lean")
    if cand.is_file():
        return cand
    which_lean = shutil.which("lean")
    return Path(which_lean) if which_lean else None


def _strip_lean_comments(src: str) -> str:
    """Single-pass lexical comment stripper preventing `-- /- ... -- -/` comment-smuggling."""
    return re.sub(r"--[^\n]*|/-.*?-/", "", src, flags=re.DOTALL)


def verify_lean4_candidate(
    lean_source: str,
    theorem_name: str,
    expected_signature: Optional[str] = None,
    require_literal_zero_axioms: bool = False,
    lean_path_dirs: Optional[List[Path]] = None,
    timeout_seconds: float = 30.0,
) -> LeanVerificationReceipt:
    """Compile `lean_source` with Lean 4.36.0, enforce `expected_signature` via a fresh
    nonce-named kernel alias `_das_sig_check_<nonce>`, and audit `#print axioms`.
    """
    t0 = time.perf_counter()
    stripped = _strip_lean_comments(lean_source)
    m_bad = FORBIDDEN_LEAN_TOKENS_RX.search(stripped)
    if m_bad:
        return LeanVerificationReceipt(
            passed=False,
            axiom_tier="REJECTED",
            axioms_used=[],
            theorem_name=theorem_name,
            diagnostics=f"FORBIDDEN_LEAN_TOKEN:{m_bad.group(0).strip()}",
            duration_ms=round((time.perf_counter() - t0) * 1000.0, 2),
        )
    short_tname = theorem_name.split(".")[-1]
    if not re.search(rf"\b(theorem|def)\s+({re.escape(theorem_name)}|{re.escape(short_tname)})\b", stripped):
        return LeanVerificationReceipt(
            passed=False,
            axiom_tier="REJECTED",
            axioms_used=[],
            theorem_name=theorem_name,
            diagnostics=f"MISSING_TARGET_DECLARATION:{theorem_name}",
            duration_ms=round((time.perf_counter() - t0) * 1000.0, 2),
        )

    lean_exe = resolve_lean436_executable()
    if lean_exe is None:
        return LeanVerificationReceipt(
            passed=False,
            axiom_tier="REJECTED",
            axioms_used=[],
            theorem_name=theorem_name,
            diagnostics="LEAN_4_36_EXECUTABLE_NOT_FOUND",
            duration_ms=round((time.perf_counter() - t0) * 1000.0, 2),
        )

    nonce = secrets.token_hex(8)
    audit_target = f"_das_sig_check_{nonce}" if expected_signature else theorem_name
    if expected_signature:
        type_clean = expected_signature.strip()
        if type_clean.startswith(":"):
            type_clean = type_clean[1:].strip()
        harness_tail = f"\ntheorem {audit_target} : {type_clean} := @{theorem_name}\n#print axioms {audit_target}\n"
    else:
        harness_tail = f"\n#print axioms {audit_target}\n"

    full_src = f"{lean_source.rstrip()}\n{harness_tail}"
    env = os.environ.copy()
    if lean_path_dirs:
        env["LEAN_PATH"] = os.pathsep.join(str(p.resolve()) for p in lean_path_dirs if p.exists())

    with tempfile.TemporaryDirectory(prefix="das_lean_verify_") as tmp_dir:
        f_lean = Path(tmp_dir) / "CandidateProof.lean"
        f_lean.write_text(full_src, encoding="utf-8")
        try:
            proc = subprocess.run(
                [str(lean_exe), str(f_lean)],
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                env=env,
                cwd=tmp_dir,
            )
        except subprocess.TimeoutExpired:
            return LeanVerificationReceipt(
                passed=False,
                axiom_tier="REJECTED",
                axioms_used=[],
                theorem_name=theorem_name,
                diagnostics=f"LEAN_TIMEOUT>{timeout_seconds}s",
                duration_ms=round((time.perf_counter() - t0) * 1000.0, 2),
            )

    dt = round((time.perf_counter() - t0) * 1000.0, 2)
    combined_out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    combined_out = (
        combined_out.replace(str(f_lean), "CandidateProof.lean")
        .replace(str(f_lean).replace("\\", "/"), "CandidateProof.lean")
        .replace(str(tmp_dir), "<lean_sandbox>")
        .replace(str(tmp_dir).replace("\\", "/"), "<lean_sandbox>")
    )
    if proc.returncode != 0:
        return LeanVerificationReceipt(
            passed=False,
            axiom_tier="REJECTED",
            axioms_used=[],
            theorem_name=theorem_name,
            diagnostics=combined_out[:600],
            duration_ms=dt,
        )

    if f"'{audit_target}' does not depend on any axioms" in combined_out:
        return LeanVerificationReceipt(
            passed=True,
            axiom_tier="LITERAL_ZERO_AXIOM",
            axioms_used=[],
            theorem_name=theorem_name,
            diagnostics=combined_out[:400],
            duration_ms=dt,
        )

    m_ax = re.search(rf"'{re.escape(audit_target)}' depends on axioms:\s*\[([^\]]*)\]", combined_out)
    axioms = [a.strip() for a in m_ax.group(1).split(",") if a.strip()] if m_ax else ["unknown_axiom"]
    allowed_std = {"propext", "Quot.sound", "Classical.choice"}
    if not set(axioms).issubset(allowed_std):
        return LeanVerificationReceipt(
            passed=False,
            axiom_tier="REJECTED",
            axioms_used=axioms,
            theorem_name=theorem_name,
            diagnostics=f"NON_STANDARD_AXIOMS:{axioms}",
            duration_ms=dt,
        )
    if require_literal_zero_axioms:
        return LeanVerificationReceipt(
            passed=False,
            axiom_tier="STANDARD_AXIOMS",
            axioms_used=axioms,
            theorem_name=theorem_name,
            diagnostics=f"LITERAL_ZERO_AXIOM_REQUIRED_BUT_USED:{axioms}",
            duration_ms=dt,
        )
    return LeanVerificationReceipt(
        passed=True,
        axiom_tier="STANDARD_AXIOMS",
        axioms_used=axioms,
        theorem_name=theorem_name,
        diagnostics=combined_out[:400],
        duration_ms=dt,
    )


def scan_repo_hygiene(repo_root: Path) -> Dict[str, Any]:
    """Scan `repo_root` for stray `.pyc` files, leaked API tokens, or hardcoded local user/drive paths."""
    secret_rxs = [
        re.compile(r"ghp_[A-Za-z0-9]{20,}"),
        re.compile(r"github_pat_[A-Za-z0-9_]{20,}"),
        re.compile(r"hf_[A-Za-z0-9]{20,}"),
        re.compile(r"sk-[A-Za-z0-9]{20,}"),
        re.compile(r"AIza[0-9A-Za-z\-_]{30,}"),
    ]
    path_rx = re.compile(
        r"(?<![A-Za-z0-9_])[A-Za-z]:(?![\\][nrt](?![A-Za-z0-9._-]))(?:[/]|[\\]{1,2})[A-Za-z0-9._-]+|(?<![A-Za-z0-9._-])/Users/[A-Za-z0-9._-]+|(?<![A-Za-z0-9._-])/home/[A-Za-z0-9._-]+"
    )
    pyc_hits: List[str] = []
    secret_hits: List[str] = []
    path_hits: List[str] = []

    for fp in repo_root.rglob("*"):
        if not fp.is_file() or ".git" in fp.parts or ".lake" in fp.parts:
            continue
        rel = str(fp.relative_to(repo_root))
        if fp.suffix.lower() == ".pyc":
            pyc_hits.append(rel)
            continue
        if fp.suffix.lower() in {".py", ".lean", ".md", ".json", ".toml", ".tex", ".txt"}:
            txt = fp.read_text(encoding="utf-8", errors="ignore")
            for rx in secret_rxs:
                if rx.search(txt):
                    secret_hits.append(rel)
            if path_rx.search(txt):
                path_hits.append(rel)

    clean = (not pyc_hits) and (not secret_hits) and (not path_hits)
    return {
        "clean": clean,
        "pyc_hits": pyc_hits,
        "secret_hits": secret_hits,
        "local_path_hits": path_hits,
    }
