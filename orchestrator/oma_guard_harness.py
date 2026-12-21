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
import unicodedata
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "sorryAx",
    "admit",
    "native_decide",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "unsafe",
    "unsafeCast",
    "extern",
    "implemented_by",
    "implementedBy",
    "lcProof",
    "lcUnreachable",
    "panic!",
    "partial",
    "CSimp",
    "csimp",
    "command_elab",
    "term_elab",
    "addDeclCore",
    "addDeclWithoutChecking",
    "addConstAsync",
    "modifyEnv",
    "setEnv",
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
    "run_tac",
    "run_meta",
    "deriving",
    "notation",
    "infixl",
    "infixr",
    "export",
    "local",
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
    r"IO\.println|IO\.eprintln|IO\.print|IO\.eprint|IO\.getStdout|IO\.getStderr|IO\.FS|IO\.Process"
    r"|println|eprintln|eprint|putStrLn|putStr|dbg_trace|dbgTrace|panic!"
    r"|#eval|#print|#reduce|#check|#exit"
    r"|elab_rules|elab|macro_rules|macro|syntax|run_cmd|run_elab|run_tac|run_meta"
    r"|Lean\.logInfo|logInfo|Lean\.logAt|logAt|Lean\.logError|logError|Lean\.logWarning|logWarning|Lean\.log"
    r"|Lean\.Kernel\.Environment\.add|Lean\.Elab\.runFrontend|Environment\.add"
    r"|MessageLog\.add|MessageLog\.append|messages\.add|addDecl|addDeclWithoutChecking|setEnv"
    r"|unsafeCast|lcProof|lcUnreachable|implementedBy"
    r"|System\.[A-Za-z0-9_]+"
    r")(?![A-Za-z0-9_])"
)
_IMPORT_LINE_RX = re.compile(rf"(?<![A-Za-z0-9_])import(?![A-Za-z0-9_])([^;\n]*)")
_IMPORT_RX = re.compile(
    rf"(?<![A-Za-z0-9_])import(?:(?:\s+)(?:all|meta|public))*(?:\s+|(?=«))({_DOTTED_IDENT_PAT})"
)
_AXIOM_DECL_RX = re.compile(rf"(?<![A-Za-z0-9_])axiom(?:\s+|(?=«))({_DOTTED_IDENT_PAT})")
_ATTR_RX = re.compile(r"@\[([^\]]*)\]")

_DECL_KEYWORDS = {
    "theorem", "lemma", "def", "abbrev", "axiom", "constant", "opaque",
    "inductive", "structure", "class", "instance",
}
_MODIFIER_KEYWORDS = {"private", "protected", "noncomputable", "partial", "nonrec", "unsafe"}
_ALL_HEAD_KEYWORDS = _DECL_KEYWORDS | _MODIFIER_KEYWORDS | {"namespace", "section", "mutual", "end", "export"}
_OPEN_STOP_KEYWORDS = _ALL_HEAD_KEYWORDS | {"example", "variable", "universe", "attribute", "open", "local", "scoped"}


def _is_lean_ident_start(ch: str) -> bool:
    if ch == "_" or ch.isalpha() or ch.isdigit():
        return True
    if ch in ("«", "»"):
        return False
    if ord(ch) > 127:
        cat = unicodedata.category(ch)
        return cat[0] in ("L", "M", "N")
    return False


def _is_lean_ident_cont(ch: str) -> bool:
    if ch in ("'", "!", "?"):
        return True
    return _is_lean_ident_start(ch)


def _normalize_ident(raw: str) -> str:
    return raw.replace("«", "").replace("»", "").removeprefix("_root_.")


def _split_dotted_segments(raw: str) -> List[str]:
    """Split a dotted Lean identifier on unquoted dots, keeping `«A.B»` as one segment."""
    segs: List[str] = []
    cur: List[str] = []
    in_g = False
    for ch in raw:
        if ch == "«":
            in_g = True
        elif ch == "»":
            in_g = False
        elif ch == "." and not in_g:
            if cur:
                segs.append("".join(cur))
                cur = []
            continue
        else:
            cur.append(ch)
    if cur:
        segs.append("".join(cur))
    if segs and segs[0] == "_root_":
        segs = segs[1:]
    return segs


def _scan_lean_code_tokens(cleaned: str) -> List[Tuple[str, str, int, int]]:
    """Guillemet-aware Lean token scanner returning (kind, text, line, col).

    Kinds: 'ident', 'attr', 'hash_cmd', 'lparen', 'rparen', 'pipe', 'assign', 'arrow', 'punct'.
    Handles Unicode letters/numbers/marks without merging math operators (`→`, `∀`, `≤`, `⟨`, `⟩`)
    into identifiers, and preserves identifier suffixes `'`, `!`, `?`.
    """
    tokens: List[Tuple[str, str, int, int]] = []
    i = 0
    n = len(cleaned)
    line = 1
    col = 1

    def _adv(k: int = 1) -> None:
        nonlocal i, line, col
        for _ in range(k):
            if cleaned[i] == "\n":
                line += 1
                col = 1
            else:
                col += 1
            i += 1

    while i < n:
        ch = cleaned[i]
        if ch.isspace():
            _adv()
            continue
        if ch == "@" and i + 1 < n and cleaned[i + 1] == "[":
            tok_line, tok_col = line, col
            start = i
            depth = 1
            _adv(2)
            while i < n and depth > 0:
                if cleaned[i] == "[":
                    depth += 1
                elif cleaned[i] == "]":
                    depth -= 1
                _adv()
            tokens.append(("attr", cleaned[start:i], tok_line, tok_col))
            continue
        if ch == "#" and i + 1 < n and (cleaned[i + 1].isalpha() or cleaned[i + 1] == "_"):
            tok_line, tok_col = line, col
            start = i
            _adv()
            while i < n and _is_lean_ident_cont(cleaned[i]):
                _adv()
            tokens.append(("hash_cmd", cleaned[start:i], tok_line, tok_col))
            continue
        if ch == "(":
            tokens.append(("lparen", "(", line, col))
            _adv()
            continue
        if ch == ")":
            tokens.append(("rparen", ")", line, col))
            _adv()
            continue
        if ch == "|":
            tokens.append(("pipe", "|", line, col))
            _adv()
            continue
        if ch == ":" and i + 1 < n and cleaned[i + 1] == "=":
            tokens.append(("assign", ":=", line, col))
            _adv(2)
            continue
        if ch == "=" and i + 1 < n and cleaned[i + 1] == ">":
            tokens.append(("arrow", "=>", line, col))
            _adv(2)
            continue
        if ch == "-" and i + 1 < n and cleaned[i + 1] == ">":
            tokens.append(("arrow", "->", line, col))
            _adv(2)
            continue
        if ch in ":;,{}[]<>\"'`":
            tokens.append(("punct", ch, line, col))
            _adv()
            continue
        if ch == "«" or _is_lean_ident_start(ch):
            tok_line, tok_col = line, col
            buf: List[str] = []
            while i < n:
                cur = cleaned[i]
                if cur == "«":
                    if buf and not buf[-1].endswith("."):
                        break
                    buf.append(cur)
                    _adv()
                    while i < n and cleaned[i] != "»":
                        buf.append(cleaned[i])
                        _adv()
                    if i < n and cleaned[i] == "»":
                        buf.append("»")
                        _adv()
                    if i < n and cleaned[i] == "." and i + 1 < n and (
                        cleaned[i + 1] == "«" or _is_lean_ident_start(cleaned[i + 1])
                    ):
                        buf.append(".")
                        _adv()
                        continue
                    break
                elif _is_lean_ident_cont(cur):
                    buf.append(cur)
                    _adv()
                elif cur == "." and i + 1 < n and (
                    cleaned[i + 1] == "«" or _is_lean_ident_start(cleaned[i + 1])
                ):
                    buf.append(".")
                    _adv()
                else:
                    break
            tokens.append(("ident", "".join(buf), tok_line, tok_col))
            continue
        tokens.append(("punct", ch, line, col))
        _adv()
    return tokens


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
    #   ("istr", 0)            interpolated <prefix>!"..." (e.g. s!/f!/m!/c!)
    #   ("raw", hash_count)    raw string r#+...+"..."+#...+ (hash_count >= 1)
    #   ("guillemet", 0)       opaque Lean 4 guillemet identifier «...»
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
                if block_depth == 0:
                    # Emit a single space on close so `import/-x-/Lean` never merges tokens!
                    out.append(" ")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if mode == "guillemet":
            out.append(ch)
            if ch == "»":
                modes.pop()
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
        if ch == "«":
            modes.append(("guillemet", 0))
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif (
            (ch.isalpha() or ch == "_")
            and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] == "_"))
        ):
            # Check interpolated string `<ident>!"..."` or raw string `r#+..."...`
            m_ip = re.match(r"[A-Za-z_][A-Za-z0-9_]*!", source[i:])
            if m_ip and i + m_ip.end() < n and source[i + m_ip.end()] == '"':
                modes.append(("istr", 0))
                out.append(" ")
                i += m_ip.end() + 1
            elif ch == "r":
                j = i + 1
                while j < n and source[j] == "#":
                    j += 1
                if j - (i + 1) >= 1 and j < n and source[j] == '"':
                    modes.append(("raw", j - (i + 1)))
                    i = j + 1
                else:
                    out.append(ch)
                    i += 1
            else:
                out.append(ch)
                i += 1
        elif ch == "'":
            if i + 2 < n and source[i + 1] == "\\":
                # Start past the escaped char (e.g. `'\''` skips `\'` so the real closing `'` terminates!)
                k = i + 3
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
    """Detect disallowed imports, shadowing, export aliases, forbidden tokens, or spoof/meta primitives."""
    try:
        cleaned = strip_lean_comments_and_strings(lean_source, strict_eof=True)
    except ValueError as exc:
        return {
            "clean": False,
            "shadow_hits": [],
            "export_hits": [],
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
    if "Cand" in allowed_norm:
        raise ValueError("'Cand' must never be listed in allowed_imports")
    disallowed_imports: List[str] = []
    # Strip guillemet identifiers when finding command keywords so `«import»` never triggers,
    # while still keeping real `import «Lean»` visible!
    cleaned_no_guillemet_kw = re.sub(r"«[^»]+»", lambda m: "«" + ("_" * (len(m.group(0)) - 2)) + "»", cleaned)
    # Match `import` statements including prefix modifiers (`meta import Safe`), post modifiers,
    # newline-separated `import\n  Foo`, and trailing extra tokens!
    _STRICT_IMPORT_MOD = re.compile(rf"(?<![A-Za-z0-9_])import(?![A-Za-z0-9_])")
    for m_kw in _STRICT_IMPORT_MOD.finditer(cleaned_no_guillemet_kw):
        pos = m_kw.end()
        tail = cleaned[pos:]
        prefix_ctx = cleaned_no_guillemet_kw[max(0, m_kw.start() - 24) : m_kw.start()]
        m_prev_mod = re.search(r"(?<![A-Za-z0-9_])(meta|public|all)[ \t]+$", prefix_ctx)
        m_full = re.match(
            rf"(?:\s+|(?=«))((?:(?:all|meta|public)\s+)*)({_DOTTED_IDENT_PAT})([ \t]+[^\s;\n]+)?",
            tail,
        )
        if not m_full:
            disallowed_imports.append("<malformed_import>")
            continue
        mods_prefix = (m_full.group(1) or "").strip()
        mod_name = _normalize_ident(m_full.group(2))
        extra_tok = (m_full.group(3) or "").strip()
        if m_prev_mod:
            disallowed_imports.append(f"{m_prev_mod.group(1)} import {mod_name}")
        elif mods_prefix:
            # Disallow `import all`, `import meta`, `import public` modifiers unconditionally.
            disallowed_imports.append(f"{mods_prefix} {mod_name}")
        elif mod_name not in allowed_norm:
            disallowed_imports.append(mod_name)
        if extra_tok and extra_tok not in ("--",):
            # Reject multi-module `import Safe Lean` trailing identifiers fail-closed.
            extra_norm = _normalize_ident(extra_tok)
            if extra_norm not in allowed_norm:
                disallowed_imports.append(extra_norm)
            else:
                disallowed_imports.append(f"<multi_import:{extra_norm}>")

    forbidden_hits: List[str] = []
    spoof_hits: List[str] = []

    for tok in FORBIDDEN_LEAN_TOKENS:
        if re.search(rf"(?<![A-Za-z0-9_]){re.escape(tok)}(?![A-Za-z0-9_])", cleaned_no_guillemet_kw):
            forbidden_hits.append(tok)
    if _AXIOM_DECL_RX.search(cleaned):
        forbidden_hits.append("axiom")
    # Collapse whitespace around dots on masked code to catch `IO . FS . writeFile`, `IO . println`, etc.
    collapsed_dots = re.sub(r"[ \t\r\n]*\.[ \t\r\n]*", ".", cleaned_no_guillemet_kw)
    for view in (cleaned, collapsed_dots):
        for m in _PRINT_SPOOF_RX.finditer(view):
            spoof_hits.append(m.group(1))
    # Reject dangerous attributes inside `@[...]` using strict word boundaries (avoids `@[my_init_tag]` FP)
    for m_attr in _ATTR_RX.finditer(cleaned):
        body = m_attr.group(1)
        if any(
            re.search(rf"\b{re.escape(k)}\b", body)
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

    # Single-pass guillemet-aware token scanner tracking scopes, exports, inductive ctors, and structure/class fields.
    tokens = _scan_lean_code_tokens(cleaned)
    scope_stack: List[Tuple[str, Optional[str]]] = []
    shadow_hits: List[Dict[str, str]] = []
    export_hits: List[Dict[str, str]] = []

    def _active_ns() -> List[str]:
        return [nm for kind, nm in scope_stack if kind == "namespace" and nm]

    def _record_decl(raw_arg: str, lineno: int, *, via: Optional[str] = None) -> None:
        norm_decl = _normalize_ident(raw_arg)
        is_rooted = raw_arg.replace("«", "").replace("»", "").startswith("_root_.")
        active = _active_ns()
        fq = norm_decl if is_rooted else (".".join(active + [norm_decl]) if active else norm_decl)
        short = norm_decl.rsplit(".", 1)[-1]
        if fq in target_set or (short in target_short and (active or is_rooted)):
            matched = [fq] if fq in target_set else target_short[short]
            hit: Dict[str, str] = {
                "line": str(lineno),
                "declared": fq,
                "shadows_target": ",".join(matched),
            }
            if via is not None:
                hit["via"] = via
                export_hits.append(hit)
            shadow_hits.append(hit)

    active_inductive: Optional[str] = None
    ind_delim_depth = 0
    active_structure: Optional[str] = None
    struct_state = "none"  # "none" | "header" | "body"
    struct_base_col = 0
    struct_delim_depth = 0
    struct_group_active = False
    struct_in_expr = False
    struct_in_binder_stmt = False
    struct_prev_was_cont = False
    struct_last_line = 0
    struct_field_names: List[Tuple[str, int]] = []
    pending_decl_col: Optional[int] = None
    idx = 0
    ntok = len(tokens)

    def _clear_block_states() -> None:
        nonlocal active_inductive, ind_delim_depth, active_structure, struct_state
        nonlocal struct_delim_depth, struct_group_active, struct_in_expr, struct_in_binder_stmt
        nonlocal struct_prev_was_cont, struct_field_names
        active_inductive = None
        ind_delim_depth = 0
        active_structure = None
        struct_state = "none"
        struct_delim_depth = 0
        struct_group_active = False
        struct_in_expr = False
        struct_in_binder_stmt = False
        struct_prev_was_cont = False
        struct_field_names = []

    def _is_expr_open(start_idx: int) -> bool:
        if ind_delim_depth > 0 or struct_delim_depth > 0:
            return True
        depth = 0
        for look in range(start_idx + 1, ntok):
            lk, lt, _, _ = tokens[look]
            if lk == "lparen" or (lk == "punct" and lt in ("{", "[")):
                depth += 1
            elif lk == "rparen" or (lk == "punct" and lt in ("}", "]")):
                if depth == 0:
                    return False
                depth -= 1
            elif depth == 0:
                if lk == "ident" and lt == "in":
                    return True
                if lk == "punct" and lt == ";":
                    return False
                if lk == "hash_cmd":
                    return False
                if lk == "ident" and lt in _OPEN_STOP_KEYWORDS:
                    return False
        return False

    while idx < ntok:
        kind, text, lineno, col = tokens[idx]
        if kind == "attr":
            if pending_decl_col is None:
                pending_decl_col = col
            idx += 1
            continue

        # Handle active structure/class state machine first so header/body/defaults/groups stay exact.
        if active_structure is not None:
            if struct_state == "body" and lineno > struct_last_line and struct_delim_depth == 0:
                if not struct_prev_was_cont:
                    struct_in_expr = False
                    struct_in_binder_stmt = False
                    struct_field_names = []
            if kind == "hash_cmd" and struct_delim_depth == 0:
                _clear_block_states()
                pending_decl_col = None
                idx += 1
                continue
            if kind == "ident" and struct_delim_depth == 0:
                if text == "open" and _is_expr_open(idx):
                    struct_prev_was_cont = False
                    struct_last_line = lineno
                    idx += 1
                    continue
                if text in ("deriving", "end", "namespace", "section", "mutual", "export", "open"):
                    _clear_block_states()
                    pending_decl_col = None
                    # fall through to normal command dispatch
                elif struct_state == "body" and text in (_DECL_KEYWORDS | _MODIFIER_KEYWORDS) and (not struct_in_expr or (col <= struct_base_col and lineno > struct_last_line)):
                    _clear_block_states()
                    # fall through to normal declaration/modifier dispatch
                elif struct_state == "header":
                    if text == "where":
                        struct_state = "body"
                        struct_in_expr = False
                        struct_in_binder_stmt = False
                        struct_field_names = []
                        struct_prev_was_cont = False
                        struct_last_line = lineno
                    idx += 1
                    continue
                else:
                    # struct_state == "body"
                    if struct_in_expr:
                        if text in ("let", "have"):
                            struct_in_binder_stmt = True
                        elif text == "in":
                            struct_in_binder_stmt = False
                        struct_prev_was_cont = text in ("in",)
                        struct_last_line = lineno
                        idx += 1
                        continue
                    if text not in _ALL_HEAD_KEYWORDS and text != "where" and col >= struct_base_col:
                        struct_field_names.append((text, lineno))
                    struct_prev_was_cont = False
                    struct_last_line = lineno
                    idx += 1
                    continue
            elif struct_state == "header":
                if kind == "lparen" or (kind == "punct" and text in ("{", "[")):
                    struct_delim_depth += 1
                elif kind == "rparen" or (kind == "punct" and text in ("}", "]")):
                    struct_delim_depth = max(0, struct_delim_depth - 1)
                elif kind == "assign" and struct_delim_depth == 0:
                    struct_state = "body"
                    struct_in_expr = False
                    struct_in_binder_stmt = False
                    struct_field_names = []
                struct_last_line = lineno
                idx += 1
                continue
            else:
                # struct_state == "body", non-ident token (or ident inside nested delimiter)
                if kind == "ident":
                    if struct_group_active and struct_delim_depth == 1 and not struct_in_expr:
                        if text not in _ALL_HEAD_KEYWORDS and text != "where":
                            struct_field_names.append((text, lineno))
                    elif text in ("let", "have"):
                        struct_in_binder_stmt = True
                    elif text == "in":
                        struct_in_binder_stmt = False
                    struct_prev_was_cont = text in ("in",)
                elif kind == "lparen" or (kind == "punct" and text in ("{", "[")):
                    if struct_delim_depth == 0 and not struct_in_expr and text in ("(", "{") and not struct_field_names:
                        struct_group_active = True
                    struct_delim_depth += 1
                    struct_prev_was_cont = False
                elif kind == "rparen" or (kind == "punct" and text in ("}", "]")):
                    struct_delim_depth = max(0, struct_delim_depth - 1)
                    if struct_delim_depth == 0 and struct_group_active:
                        struct_group_active = False
                        struct_in_expr = False
                        struct_field_names = []
                    struct_prev_was_cont = False
                elif kind == "punct" and text == ":":
                    if (struct_delim_depth == 0 and not struct_in_expr) or (struct_group_active and struct_delim_depth == 1 and not struct_in_expr):
                        for fnm, fln in struct_field_names:
                            _record_decl(f"{active_structure}.{fnm}", fln)
                        struct_field_names = []
                        struct_in_expr = True
                    struct_prev_was_cont = True
                elif kind == "assign":
                    if (struct_delim_depth == 0 and not struct_in_expr) or (struct_group_active and struct_delim_depth == 1 and not struct_in_expr):
                        for fnm, fln in struct_field_names:
                            _record_decl(f"{active_structure}.{fnm}", fln)
                        struct_field_names = []
                        struct_in_expr = True
                    struct_prev_was_cont = True
                elif kind == "punct" and text == ";":
                    if struct_delim_depth == 0 and not struct_in_binder_stmt:
                        struct_in_expr = False
                        struct_field_names = []
                    struct_prev_was_cont = False
                elif kind in ("arrow", "pipe") or (kind == "punct" and text in ("→", "+", "*", ",")):
                    struct_prev_was_cont = True
                else:
                    struct_prev_was_cont = False
                struct_last_line = lineno
                idx += 1
                continue

        if kind != "ident":
            if active_inductive is not None:
                if kind == "lparen" or (kind == "punct" and text in ("{", "[")):
                    ind_delim_depth += 1
                elif kind == "rparen" or (kind == "punct" and text in ("}", "]")):
                    ind_delim_depth = max(0, ind_delim_depth - 1)
                elif kind == "pipe" and ind_delim_depth == 0:
                    if idx + 1 < ntok and tokens[idx + 1][0] == "ident":
                        ctor_raw = tokens[idx + 1][1]
                        _record_decl(f"{active_inductive}.{ctor_raw}", tokens[idx + 1][2])
                        idx += 2
                        continue
            if kind == "hash_cmd":
                _clear_block_states()
                pending_decl_col = None
            idx += 1
            continue

        if text == "deriving":
            _clear_block_states()
            pending_decl_col = None
            idx += 1
            continue
        if text == "open":
            if not _is_expr_open(idx):
                _clear_block_states()
                pending_decl_col = None
            idx += 1
            continue
        if text in _MODIFIER_KEYWORDS:
            if pending_decl_col is None:
                pending_decl_col = col
            idx += 1
            continue
        if text == "namespace" and idx + 1 < ntok and tokens[idx + 1][0] == "ident":
            _clear_block_states()
            pending_decl_col = None
            ns_raw = tokens[idx + 1][1]
            for seg in _split_dotted_segments(ns_raw):
                if seg:
                    scope_stack.append(("namespace", seg))
            idx += 2
            continue
        if text == "section":
            _clear_block_states()
            pending_decl_col = None
            sec_name: Optional[str] = None
            if (
                idx + 1 < ntok
                and tokens[idx + 1][0] == "ident"
                and tokens[idx + 1][2] == lineno
                and tokens[idx + 1][1] not in _ALL_HEAD_KEYWORDS
            ):
                sec_name = _normalize_ident(tokens[idx + 1][1])
                idx += 2
            else:
                idx += 1
            scope_stack.append(("section", sec_name))
            continue
        if text == "mutual":
            _clear_block_states()
            pending_decl_col = None
            scope_stack.append(("mutual", None))
            idx += 1
            continue
        if text == "end":
            _clear_block_states()
            pending_decl_col = None
            end_raw: Optional[str] = None
            if (
                idx + 1 < ntok
                and tokens[idx + 1][0] == "ident"
                and tokens[idx + 1][1] not in _ALL_HEAD_KEYWORDS
            ):
                end_raw = tokens[idx + 1][1]
                idx += 2
            else:
                idx += 1
            if scope_stack:
                if end_raw is not None:
                    segs = _split_dotted_segments(end_raw)
                    slen = len(segs)
                    for s_idx in range(len(scope_stack) - slen, -1, -1):
                        if [scope_stack[s_idx + k][1] for k in range(slen)] == segs:
                            del scope_stack[s_idx:]
                            break
                else:
                    scope_stack.pop()
            continue
        if text == "export":
            _clear_block_states()
            pending_decl_col = None
            if (
                idx + 2 < ntok
                and tokens[idx + 1][0] == "ident"
                and tokens[idx + 2][0] == "lparen"
            ):
                j = idx + 3
                while j < ntok and tokens[j][0] != "rparen":
                    if tokens[j][0] == "ident":
                        _record_decl(tokens[j][1], lineno, via="export")
                    j += 1
                idx = j + 1 if j < ntok else ntok
                continue
            idx += 1
            continue
        if text in _DECL_KEYWORDS and idx + 1 < ntok and tokens[idx + 1][0] == "ident":
            decl_col = pending_decl_col if pending_decl_col is not None else col
            _clear_block_states()
            pending_decl_col = None
            raw_decl = tokens[idx + 1][1]
            _record_decl(raw_decl, lineno)
            if text == "inductive":
                active_inductive = raw_decl
            elif text in ("structure", "class"):
                active_structure = raw_decl
                struct_state = "header"
                struct_base_col = decl_col
                struct_last_line = lineno
            idx += 2
            continue
        if text in ("example", "variable", "universe", "attribute", "local", "scoped"):
            if text != "local" and text != "scoped":
                _clear_block_states()
            pending_decl_col = None
        idx += 1

    return {
        "clean": (
            (not shadow_hits)
            and (not forbidden_hits)
            and (not spoof_hits)
            and (not disallowed_imports)
        ),
        "shadow_hits": shadow_hits,
        "export_hits": export_hits,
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
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*", name):
            raise ValueError(f"Invalid Lean theorem name {raw!r}")
        if "_root_" in name.split("."):
            raise ValueError(f"Disallowed '_root_' segment in theorem name {raw!r}")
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
    if not expected_targets:
        return {
            "passed": False,
            "error": "expected_targets must be non-empty",
            "axioms_by_target": {},
            "duplicate_targets": [],
            "unexpected_targets": [],
            "sorry_warnings": [],
            "spoofed_lines_ignored": 0,
        }
    norm_list = [t.removeprefix("_root_.") for t in expected_targets]
    if len(norm_list) != len(set(norm_list)):
        return {
            "passed": False,
            "error": "expected_targets contains duplicate entries",
            "axioms_by_target": {},
            "duplicate_targets": sorted({t for t in norm_list if norm_list.count(t) > 1}),
            "unexpected_targets": [],
            "sorry_warnings": [],
            "spoofed_lines_ignored": 0,
        }
    if ("\r" in stdout_text.replace("\r\n", "\n")) or any(
        ch in stdout_text for ch in ("\u2028", "\u2029", "\x85", "\x0c", "\x0b")
    ):
        return {
            "passed": False,
            "error": "Disallowed control/Unicode line separator or bare CR detected in verifier output",
            "axioms_by_target": {},
            "duplicate_targets": [],
            "unexpected_targets": [],
            "sorry_warnings": [],
            "spoofed_lines_ignored": 0,
        }
    raw_lines = re.split(r"\r?\n", stdout_text)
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
            "unexpected_targets": [],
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
    # Fold Lean 4.36.0 wrapped multi-line `'foo' depends on axioms: [\n  a,\n  b]` blocks.
    folded_post_lines: List[str] = []
    pending = ""
    for ln_raw in raw_lines[start_idx + 1 :]:
        ln = ln_raw.strip()
        if not ln:
            continue
        if pending:
            pending = f"{pending} {ln}"
            if "]" in ln:
                folded_post_lines.append(pending)
                pending = ""
        elif "depends on axioms: [" in ln and "]" not in ln:
            pending = ln
        else:
            folded_post_lines.append(ln)
    if pending:
        folded_post_lines.append(pending)

    expected_norm = set(norm_list)
    axioms_by_target: Dict[str, List[str]] = {}
    duplicate_targets: List[str] = []
    unexpected_targets: List[str] = []
    unexpected_lines: List[str] = []
    for ln in folded_post_lines:
        m = _AXIOMS_LINE_RX.match(ln)
        if not m:
            unexpected_lines.append(ln)
            continue
        tgt, status, raw_ax = m.group(1), m.group(2), m.group(3)
        if tgt not in expected_norm:
            unexpected_targets.append(tgt)
            continue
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

    for t in norm_list:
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
        and (not unexpected_targets)
        and (not sorry_warnings)
        and (not unexpected_lines)
    )
    return {
        "passed": passed,
        "nonce": nonce,
        "spoofed_lines_ignored": spoofed_before,
        "missing_targets": missing,
        "duplicate_targets": duplicate_targets,
        "unexpected_targets": unexpected_targets,
        "sorry_warnings": sorry_warnings,
        "unexpected_lines": unexpected_lines,
        "disallowed_axioms": disallowed,
        "axioms_by_target": axioms_by_target,
    }


def _sanitized_lean_env(td_path: Path, *, include_td_in_lean_path: bool) -> Dict[str, str]:
    """Build a minimal environment omitting secrets/tokens and untrusted inherited LEAN_PATH."""
    keep_keys = (
        "PATH",
        "SYSTEMROOT",
        "WINDIR",
        "COMSPEC",
        "TEMP",
        "TMP",
        "TMPDIR",
        "HOME",
        "USERPROFILE",
        "APPDATA",
        "LOCALAPPDATA",
        "ELAN_HOME",
        "LANG",
        "LC_ALL",
    )
    env: Dict[str, str] = {}
    for k in keep_keys:
        if k in os.environ:
            env[k] = os.environ[k]
    if include_td_in_lean_path:
        env["LEAN_PATH"] = str(td_path)
    return env


def _run_lean_bounded(cmd: List[str], *, cwd: Path, env: Dict[str, str], timeout_s: float) -> Tuple[int, str, str]:
    """Execute Lean subprocess and terminate its process group on timeout."""
    import signal

    kwargs: Dict[str, Any] = dict(
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if os.name == "nt":
        kwargs["creationflags"] = getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
    else:
        kwargs["start_new_session"] = True
    proc = subprocess.Popen(cmd, **kwargs)
    try:
        out, err = proc.communicate(timeout=timeout_s)
        return int(proc.returncode), out or "", err or ""
    except subprocess.TimeoutExpired:
        try:
            if os.name == "nt":
                subprocess.run(
                    ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                    capture_output=True,
                    timeout=5,
                    check=False,
                )
            else:
                os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except Exception:
            proc.kill()
        out, err = proc.communicate()
        raise subprocess.TimeoutExpired(cmd=cmd, timeout=timeout_s, output=out, stderr=err)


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
    if any(_normalize_ident(a) == "Cand" for a in allowed_imports):
        raise ValueError("'Cand' must never be listed in allowed_imports")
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
        driver_file = td_path / "AuditDriver.lean"
        cand_file.write_text(lean_source.rstrip() + "\n", encoding="utf-8")
        driver_file.write_text("import Cand\n\n" + audit["snippet"], encoding="utf-8")

        cand_env = _sanitized_lean_env(td_path, include_td_in_lean_path=bool(allowed_imports))
        drv_env = _sanitized_lean_env(td_path, include_td_in_lean_path=True)

        cand_rc, cand_out, cand_err = _run_lean_bounded(
            [lean_bin, "-o", "Cand.olean", "Cand.lean"],
            cwd=td_path,
            env=cand_env,
            timeout_s=timeout_s,
        )
        if cand_rc != 0:
            return {
                "passed": False,
                "stage": "lean_compile",
                "returncode": cand_rc,
                "stdout": cand_out[:2000],
                "stderr": cand_err[:2000],
                "static": static,
            }
        # Reject any sorry warning emitted during candidate compilation across BOTH stdout and stderr.
        cand_combined = cand_out + "\n" + cand_err
        cand_sorry = (
            "uses 'sorry'" in cand_combined
            or "uses `sorry`" in cand_combined
            or "declaration uses sorry" in cand_combined
        )
        if cand_sorry:
            return {
                "passed": False,
                "stage": "candidate_sorry_warning",
                "stdout": cand_out[:2000],
                "stderr": cand_err[:2000],
                "static": static,
            }

        drv_rc, drv_out, drv_err = _run_lean_bounded(
            [lean_bin, "AuditDriver.lean"],
            cwd=td_path,
            env=drv_env,
            timeout_s=timeout_s,
        )
        if drv_rc != 0:
            return {
                "passed": False,
                "stage": "driver_compile",
                "returncode": drv_rc,
                "stdout": drv_out[:2000],
                "stderr": drv_err[:2000],
                "static": static,
            }

    drv_combined = drv_out + "\n" + drv_err
    if (
        "uses 'sorry'" in drv_combined
        or "uses `sorry`" in drv_combined
        or "declaration uses sorry" in drv_combined
    ):
        return {
            "passed": False,
            "stage": "driver_sorry_warning",
            "stdout": drv_out[:2000],
            "stderr": drv_err[:2000],
            "static": static,
        }

    parsed = parse_nonce_guarded_axioms(
        drv_out,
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
