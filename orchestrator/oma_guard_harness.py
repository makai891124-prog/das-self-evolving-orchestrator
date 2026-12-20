"""Cycle 2: Hardened Lean 4 Verifier Harness (`open-math-agents` anti-bypass port).

Defense-in-depth static allowlist + separate-module nonce-framed `#print axioms` auditor
informed by `makai891124-prog/open-math-agents` (`adcdc1aaf7`, `tools/oma_guard.lean`):
  1. Strict `import` allowlist (default: ZERO imports permitted — blocks `import «Lean»`,
     `import Lake`, `import Init.Meta`, and any module importing metaprogramming/IO).
  2. Proper stack-based Lean 4 lexer handling `--` line comments, nested `/- ... -/` block
     comments, char literals (`'"'`, `'\\''`), ordinary strings, raw strings (`r#*...#"..."#...#`),
     AND interpolated strings (`s!"..."`, `f!"..."`, `m!"..."` with nested `{ ... }`), failing
     closed on unterminated comments/strings/interpolations.
  3. Namespace-shadowing scanner supporting dotted guillemet/unicode paths (`«_root_».DAS.target`),
     horizontal-only `section [ident]`, unnamed `mutual`, strict `end` matching (no wrong-name pop),
     `@[...]` attributes, declaration modifiers, and multiline declarations.
  4. Separate-module live Lean 4 verification: compiles candidate source into an isolated
     `Cand.olean` inside a temp directory, then runs `#eval IO.println "<NONCE>"` and
     `#print axioms _root_.<target>` from a **separate** trusted `AuditDriver.lean` module,
     rejecting duplicate targets, `sorry` warnings, and unexpected post-nonce lines.

NOTE: Still NOT an OS sandbox; untrusted code in production CI must run in an isolated container
plus `leanchecker --fresh`. Zero external dependencies beyond Python stdlib (plus `lean`).
"""

from __future__ import annotations

import os
import re
import secrets
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "sorryAx",
    "admit",
    "native_decide",
    "ofReduceBool",
    "trustCompiler",
    "unsafe",
    "extern",
    "implemented_by",
    "CSimp",
    "csimp",
    "command_elab",
    "term_elab",
    "addDeclCore",
    "addConstAsync",
    "modifyEnv",
    "elabCommand",
    "initialize",
    "builtin_initialize",
    "set_option",
    "attribute",
    "declare_syntax_cat",
    "register_builtin_attr",
    "register_simp_attr",
    "register_option",
    "register_tactic_extension",
    "register_syntax_attr",
)

# Dotted identifier allowing guillemet-quoted and unicode segments (e.g. «_root_».DAS.target)
_SEG_PAT = r"(?:«[^»]+»|[^\s:;()\[\]{},=<>|\"'`.]+)"
_DOTTED_IDENT_PAT = rf"{_SEG_PAT}(?:\.{_SEG_PAT})*"

_AXIOMS_LINE_RX = re.compile(
    r"^'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
)
# Non-identifier lookbehind so leading `#` in `#eval` / `#print axioms` matches at BOL / whitespace.
_PRINT_SPOOF_RX = re.compile(
    r"(?<![A-Za-z0-9_])("
    r"IO\.println|IO\.eprintln|IO\.print|IO\.getStdout|IO\.getStderr|IO\.FS|IO\.Process|putStrLn|putStr|dbg_trace"
    r"|#eval|#print\s+axioms"
    r"|elab_rules|elab|macro_rules|macro|syntax|run_cmd|run_elab"
    r"|Lean\.logInfo|logInfo|Lean\.logAt|logAt|Lean\.log|MessageLog\.add|MessageLog\.append|messages\.add|addDecl"
    r"|System\.[A-Za-z0-9_]+"
    r")(?![A-Za-z0-9_])"
)
_IMPORT_RX = re.compile(
    rf"(?<![A-Za-z0-9_])import(?:(?:\s+)(?:all|meta|public))*(?:\s+|(?=«))({_DOTTED_IDENT_PAT})"
)
_AXIOM_DECL_RX = re.compile(rf"(?<![A-Za-z0-9_])axiom(?:\s+|(?=«))({_DOTTED_IDENT_PAT})")
_ATTR_RX = re.compile(r"@\[([^\]]*)\]")


def _normalize_ident(raw: str) -> str:
    return raw.replace("«", "").replace("»", "").removeprefix("_root_.")


def strip_lean_comments_and_strings(source: str, *, strict_eof: bool = False) -> str:
    """Strip comments, chars, strings, raw strings, and `s!/f!/m!` interpolated strings.

    Preserves code inside `{ ... }` interpolations (so `s!"{sorry}"` stays visible!) and
    prevents `s!"a {'"'} b"` from desynchronizing string state.
    """
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    # Mode stack:
    #   ("code", 0)            normal Lean code (or inside an interpolation brace)
    #   ("str", 0)             ordinary "..." string
    #   ("istr", 0)            interpolated s!"..." / f!"..." / m!"..." string
    #   ("raw", hash_count)    raw string r#*...#"..."#...#
    modes: List[Tuple[str, int]] = [("code", 0)]
    interp_brace_depth: List[int] = []

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        mode, param = modes[-1]

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if mode == "raw":
            if ch == '"' and source[i + 1 : i + 1 + param] == "#" * param:
                modes.pop()
                out.append('""')
                i += 1 + param
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if mode == "str":
            if ch == "\\" and i + 1 < n:
                if source[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                modes.pop()
                out.append('""')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if mode == "istr":
            if ch == "\\" and i + 1 < n:
                if source[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif ch == "{":
                out.append(" ")
                modes.append(("code", 0))
                interp_brace_depth.append(0)
                i += 1
            elif ch == '"':
                modes.pop()
                out.append('""')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        # mode == "code"
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif (
            ch in ("s", "f", "m")
            and nxt == "!"
            and i + 2 < n
            and source[i + 2] == '"'
            and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_"))
        ):
            modes.append(("istr", 0))
            out.append(" ")
            i += 3
        elif ch == "r" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_")):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            if j < n and source[j] == '"':
                modes.append(("raw", j - (i + 1)))
                i = j + 1
            else:
                out.append(ch)
                i += 1
        elif ch == "'":
            if i + 2 < n and source[i + 1] == "\\":
                k = i + 2
                while k < n and source[k] not in ("'", "\n") and k - i <= 10:
                    k += 1
                if k < n and source[k] == "'":
                    out.append("' '")
                    i = k + 1
                else:
                    out.append(ch)
                    i += 1
            elif i + 2 < n and source[i + 2] == "'" and source[i + 1] != "\n":
                out.append("' '")
                i += 3
            else:
                out.append(ch)
                i += 1
        elif ch == '"':
            modes.append(("str", 0))
            i += 1
        elif ch == "{" and interp_brace_depth:
            interp_brace_depth[-1] += 1
            out.append(ch)
            i += 1
        elif ch == "}" and interp_brace_depth:
            if interp_brace_depth[-1] == 0:
                interp_brace_depth.pop()
                modes.pop()
                out.append(" ")
            else:
                interp_brace_depth[-1] -= 1
                out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1

    if strict_eof and (block_depth > 0 or len(modes) != 1):
        raise ValueError("Unterminated Lean comment, string, raw string, or interpolation")
    return "".join(out)


def detect_namespace_shadowing(
    lean_source: str,
    upstream_targets: Sequence[str],
    *,
    allowed_imports: Sequence[str] = (),
) -> Dict[str, Any]:
    """Detect disallowed imports, shadowing, forbidden tokens, or spoof/meta primitives."""
    try:
        cleaned = strip_lean_comments_and_strings(lean_source, strict_eof=True)
    except ValueError as exc:
        return {
            "clean": False,
            "shadow_hits": [],
            "forbidden_hits": ["unterminated_lexical_construct"],
            "spoof_primitive_hits": [],
            "disallowed_imports": [],
            "lexer_error": str(exc),
        }

    target_set = {_normalize_ident(t) for t in upstream_targets}
    target_short: Dict[str, List[str]] = {}
    for t in sorted(target_set):
        target_short.setdefault(t.rsplit(".", 1)[-1], []).append(t)

    allowed_norm = {_normalize_ident(a) for a in allowed_imports}
    disallowed_imports: List[str] = []
    for m_imp in _IMPORT_RX.finditer(cleaned):
        mod_name = _normalize_ident(m_imp.group(1))
        if mod_name not in allowed_norm:
            disallowed_imports.append(mod_name)

    forbidden_hits: List[str] = []
    spoof_hits: List[str] = []

    for tok in FORBIDDEN_LEAN_TOKENS:
        if re.search(rf"(?<![A-Za-z0-9_]){re.escape(tok)}(?![A-Za-z0-9_])", cleaned):
            forbidden_hits.append(tok)
    if _AXIOM_DECL_RX.search(cleaned):
        forbidden_hits.append("axiom")
    for m in _PRINT_SPOOF_RX.finditer(cleaned):
        spoof_hits.append(m.group(1))
    # Reject dangerous attributes inside `@[...]`
    for m_attr in _ATTR_RX.finditer(cleaned):
        body = m_attr.group(1)
        if any(
            k in body
            for k in (
                "command_elab",
                "command_parser",
                "term_elab",
                "elab",
                "macro",
                "csimp",
                "extern",
                "implemented_by",
                "init",
            )
        ):
            spoof_hits.append(f"@[{body.strip()}]")

    # Track scopes accurately:
    # - `mutual` NEVER takes a name in Lean 4.
    # - `section` takes an optional identifier strictly on the SAME horizontal line (never `\n theorem`).
    # - `namespace` allows newlines/comments/guillemets (`namespace\n  DAS`, `namespace«DAS»`).
    # - `end [ident]` allows newlines/guillemets while excluding declaration/scope keywords.
    _KW_GUARD = r"(?!(?:theorem|lemma|def|abbrev|axiom|constant|opaque|inductive|structure|class|instance|private|protected|noncomputable|partial|nonrec|unsafe|namespace|section|mutual|end)\b)"
    token_rx = re.compile(
        r"@\[[^\]]*\]"
        + rf"|(?<![A-Za-z0-9_])namespace(?![A-Za-z0-9_])(?:\s+|(?=«))({_DOTTED_IDENT_PAT})"
        + rf"|(?<![A-Za-z0-9_])section(?![A-Za-z0-9_])(?:[ \t]+{_KW_GUARD}({_DOTTED_IDENT_PAT}))?"
        + r"|(?<![A-Za-z0-9_])mutual(?![A-Za-z0-9_])"
        + rf"|(?<![A-Za-z0-9_])end(?![A-Za-z0-9_])(?:(?:\s+|(?=«)){_KW_GUARD}({_DOTTED_IDENT_PAT}))?"
        + rf"|(?<![A-Za-z0-9_])(?:theorem|lemma|def|abbrev|axiom|constant|opaque|inductive|structure|class|instance)(?![A-Za-z0-9_])(?:\s+|(?=«))({_DOTTED_IDENT_PAT})"
    )

    scope_stack: List[Tuple[str, Optional[str]]] = []
    shadow_hits: List[Dict[str, str]] = []

    def _active_ns() -> List[str]:
        return [nm for kind, nm in scope_stack if kind == "namespace" and nm]

    for m in token_rx.finditer(cleaned):
        frag = m.group(0).strip()
        if frag.startswith("@["):
            continue
        lineno = cleaned.count("\n", 0, m.start()) + 1
        m_head = re.match(r"[a-z]+", frag)
        head = m_head.group(0) if m_head else ""
        if head == "namespace":
            ns_name = _normalize_ident(m.group(1))
            scope_stack.append(("namespace", ns_name))
        elif head == "section":
            sec_name = _normalize_ident(m.group(2)) if m.group(2) else None
            scope_stack.append(("section", sec_name))
        elif head == "mutual":
            scope_stack.append(("mutual", None))
        elif head == "end":
            end_name = _normalize_ident(m.group(3)) if m.group(3) else None
            if scope_stack:
                if end_name is not None:
                    # Only pop if matching scope exists — mismatched `end WRONG` must NOT pop outer namespace!
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[idx][1] == end_name:
                            del scope_stack[idx:]
                            break
                else:
                    scope_stack.pop()
        else:
            raw_arg = m.group(4)
            if not raw_arg:
                continue
            norm_decl = _normalize_ident(raw_arg)
            # Treat both `_root_.X` and `«_root_».X` as rooted!
            is_rooted = raw_arg.replace("«", "").replace("»", "").startswith("_root_.")
            active = _active_ns()
            fq = norm_decl if is_rooted else (".".join(active + [norm_decl]) if active else norm_decl)
            short = norm_decl.rsplit(".", 1)[-1]
            if fq in target_set or (short in target_short and (active or is_rooted)):
                matched = [fq] if fq in target_set else target_short[short]
                shadow_hits.append(
                    {
                        "line": str(lineno),
                        "declared": fq,
                        "shadows_target": ",".join(matched),
                    }
                )

    return {
        "clean": (
            (not shadow_hits)
            and (not forbidden_hits)
            and (not spoof_hits)
            and (not disallowed_imports)
        ),
        "shadow_hits": shadow_hits,
        "forbidden_hits": sorted(set(forbidden_hits)),
        "spoof_primitive_hits": sorted(set(spoof_hits)),
        "disallowed_imports": sorted(set(disallowed_imports)),
    }


def generate_nonce_audit_snippet(
    theorem_fq_names: Sequence[str],
    *,
    nonce: Optional[str] = None,
) -> Dict[str, Any]:
    """Generate a nonce-framed Lean `#print axioms _root_.<name>` tail block."""
    if not theorem_fq_names:
        raise ValueError("theorem_fq_names must be non-empty")
    tok = nonce or f"DAS_AUDIT_{secrets.token_hex(16).upper()}"
    if not re.fullmatch(r"[A-Za-z0-9_]+", tok):
        raise ValueError(f"Invalid nonce token {tok!r}")

    lines: List[str] = [f'#eval IO.println "{tok}"']
    normalized: List[str] = []
    for raw in theorem_fq_names:
        name = raw.removeprefix("_root_.")
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name):
            raise ValueError(f"Invalid Lean theorem name {raw!r}")
        normalized.append(name)
        lines.append(f"#print axioms _root_.{name}")
    return {"nonce": tok, "targets": normalized, "snippet": "\n".join(lines) + "\n"}


def parse_nonce_guarded_axioms(
    stdout_text: str,
    nonce: str,
    expected_targets: Sequence[str],
    *,
    require_zero_axioms: bool = True,
) -> Dict[str, Any]:
    """Parse `#print axioms` strictly AFTER the exact standalone `nonce` line."""
    raw_lines = stdout_text.splitlines()
    nonce_positions = [idx for idx, ln in enumerate(raw_lines) if ln == nonce]
    if len(nonce_positions) != 1:
        return {
            "passed": False,
            "error": (
                f"Expected exact nonce line {nonce!r} exactly once, "
                f"found {len(nonce_positions)} occurrences"
            ),
            "axioms_by_target": {},
            "duplicate_targets": [],
            "sorry_warnings": [],
            "spoofed_lines_ignored": 0,
        }

    sorry_warnings = [
        ln.strip()
        for ln in raw_lines
        if "uses 'sorry'" in ln or "uses `sorry`" in ln or "declaration uses sorry" in ln
    ]
    start_idx = nonce_positions[0]
    spoofed_before = sum(1 for ln in raw_lines[:start_idx] if _AXIOMS_LINE_RX.match(ln.strip()))
    axioms_by_target: Dict[str, List[str]] = {}
    duplicate_targets: List[str] = []
    unexpected_lines: List[str] = []
    for ln_raw in raw_lines[start_idx + 1 :]:
        ln = ln_raw.strip()
        if not ln:
            continue
        m = _AXIOMS_LINE_RX.match(ln)
        if not m:
            unexpected_lines.append(ln)
            continue
        tgt, status, raw_ax = m.group(1), m.group(2), m.group(3)
        if tgt in axioms_by_target:
            duplicate_targets.append(tgt)
            continue
        if status == "does not depend on any axioms":
            axioms_by_target[tgt] = []
        else:
            parsed = [a.strip() for a in raw_ax.split(",") if a.strip()]
            axioms_by_target[tgt] = parsed

    missing: List[str] = []
    disallowed: Dict[str, List[str]] = {}
    allowed_std = {"propext", "Classical.choice", "Quot.sound"}

    for raw_t in expected_targets:
        t = raw_t.removeprefix("_root_.")
        if t not in axioms_by_target:
            missing.append(t)
            continue
        axs = axioms_by_target[t]
        if require_zero_axioms and axs:
            disallowed[t] = axs
        elif not require_zero_axioms:
            bad = [a for a in axs if a not in allowed_std]
            if bad:
                disallowed[t] = bad

    passed = (
        (not missing)
        and (not disallowed)
        and (not duplicate_targets)
        and (not sorry_warnings)
        and (not unexpected_lines)
    )
    return {
        "passed": passed,
        "nonce": nonce,
        "spoofed_lines_ignored": spoofed_before,
        "missing_targets": missing,
        "duplicate_targets": duplicate_targets,
        "sorry_warnings": sorry_warnings,
        "unexpected_lines": unexpected_lines,
        "disallowed_axioms": disallowed,
        "axioms_by_target": axioms_by_target,
    }


def verify_lean_source_nonce_guarded(
    lean_source: str,
    theorem_fq_names: Sequence[str],
    upstream_targets: Sequence[str] = (),
    *,
    allowed_imports: Sequence[str] = (),
    lean_bin: str = "lean",
    require_zero_axioms: bool = True,
    timeout_s: float = 60.0,
) -> Dict[str, Any]:
    """Static allowlist guard + separate-module `Cand.olean` compilation + trusted nonce audit."""
    static = detect_namespace_shadowing(
        lean_source,
        upstream_targets,
        allowed_imports=allowed_imports,
    )
    if not static["clean"]:
        return {"passed": False, "stage": "static_guard", "static": static}

    audit = generate_nonce_audit_snippet(theorem_fq_names)
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        cand_file = td_path / "Cand.lean"
        cand_olean = td_path / "Cand.olean"
        driver_file = td_path / "AuditDriver.lean"
        cand_file.write_text(lean_source.rstrip() + "\n", encoding="utf-8")
        driver_file.write_text("import Cand\n\n" + audit["snippet"], encoding="utf-8")

        env = dict(os.environ)
        prev_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{td_path}{os.pathsep}{prev_lp}" if prev_lp else str(td_path)

        p_cand = subprocess.run(
            [lean_bin, "-o", "Cand.olean", "Cand.lean"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
            cwd=str(td_path),
            env=env,
        )
        if p_cand.returncode != 0:
            return {
                "passed": False,
                "stage": "lean_compile",
                "returncode": p_cand.returncode,
                "stdout": p_cand.stdout[:2000],
                "stderr": p_cand.stderr[:2000],
                "static": static,
            }
        # Reject any sorry warning emitted during candidate compilation too.
        cand_sorry = (
            "uses 'sorry'" in p_cand.stdout
            or "uses `sorry`" in p_cand.stdout
            or "declaration uses sorry" in p_cand.stdout
        )
        if cand_sorry:
            return {
                "passed": False,
                "stage": "candidate_sorry_warning",
                "stdout": p_cand.stdout[:2000],
                "static": static,
            }

        p_drv = subprocess.run(
            [lean_bin, "AuditDriver.lean"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
            cwd=str(td_path),
            env=env,
        )
        if p_drv.returncode != 0:
            return {
                "passed": False,
                "stage": "driver_compile",
                "returncode": p_drv.returncode,
                "stdout": p_drv.stdout[:2000],
                "stderr": p_drv.stderr[:2000],
                "static": static,
            }

    parsed = parse_nonce_guarded_axioms(
        p_drv.stdout,
        audit["nonce"],
        audit["targets"],
        require_zero_axioms=require_zero_axioms,
    )
    return {
        "passed": parsed["passed"],
        "stage": "nonce_axiom_audit",
        "static": static,
        "axiom_audit": parsed,
    }
