"""Read only the pinned TIP fragment. No Lean supplied by the caller."""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
OPS = {"++": "cat", "drop": "omitN", "map": "each", "take": "grab",
       "zip": "pairUp", "filter": "keep", "dropWhile": "spanR", "takeWhile": "spanL"}


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def conjecture(source):
    tokens = re.findall(r"\(|\)|[^\s()]+", re.sub(r";[^\n]*", "", source))
    stack = [[]]
    for tok in tokens:
        if tok == "(":
            stack.append([])
        elif tok == ")":
            last = stack.pop()
            stack[-1].append(last)
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise ValueError("unbalanced TIP input")
    (goal,) = [x for x in stack[0] if x[0] == "prove"]
    return goal


@dataclass
class Task:
    key: str
    statement: str
    ops: list
    numbers: list
    lists: list
    predicates: list

    @property
    def shape(self):
        return "count" if self.numbers else "predicate" if self.predicates else "structural"


def translate(key, source):
    prove, (par, params, (quantifier, binders, (eq, left, right))) = conjecture(source)
    if [prove, par, quantifier, eq] != ["prove", "par", "forall", "="]:
        raise ValueError("outside supported TIP fragment")
    names = [v for v, _ in binders]
    if not re.fullmatch(r"\d{2}", key) or any(
            not re.fullmatch(r"[a-z][a-z0-9]*", v) for v in params + names):
        raise ValueError("invalid identifier")

    def typ(x):
        if isinstance(x, str) and x in params + ["Nat", "Bool"]:
            return x
        if isinstance(x, list) and x[0] == "list" and len(x) == 2:
            return f"List ({typ(x[1])})"
        if isinstance(x, list) and x[0] == "=>" and len(x) == 3:
            return f"({typ(x[1])} → {typ(x[2])})"
        raise ValueError("unsupported type")

    ops = []

    def term(x):
        if isinstance(x, str) and x in names:
            return x
        if not isinstance(x, list) or x[0] not in OPS or len(x) != 3:
            raise ValueError("unsupported symbol")
        op = OPS[x[0]]
        if op not in ops:
            ops.append(op)
        return f"({op} {term(x[1])} {term(x[2])})"

    decl = " ".join(f"({n} : {typ(t)})" for n, t in binders)
    statement = (f"theorem tip{key} {{{' '.join(params)} : Type}} {decl} : "
                 f"{term(left)} = {term(right)}")
    return Task(key, statement, ops, [n for n, t in binders if t == "Nat"],
                [n for n, t in binders if t[0] == "list"],
                [n for n, t in binders if t[0] == "=>" and t[-1] == "Bool"])


def tasks():
    queue = json.loads((ROOT / "queue.json").read_text(encoding="utf8"))
    if queue["points_weight"] != 0 or not 1 <= len(queue["tasks"]) <= 32:
        raise ValueError("invalid queue")
    seen = set()
    for entry in queue["tasks"]:
        key = entry["key"]
        if not re.fullmatch(r"\d{2}", key) or key in seen:
            raise ValueError("invalid or repeated key")
        seen.add(key)
        source = (ROOT / "source" / f"prop_{key}.smt2").read_text(encoding="utf8")
        job = translate(key, source)
        if (digest(source) != entry["source_sha256"] or
                digest(job.statement) != entry["statement_sha256"]):
            raise ValueError("source or statement drift")
        yield job
