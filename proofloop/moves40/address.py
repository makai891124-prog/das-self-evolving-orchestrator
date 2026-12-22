"""Fit scalar operations and ask the model to invent the address expressions independently."""

from .derive import *


def rules40():
    rules = {}
    for label, stats in read(HOME40 / "motifs.json").items():
        n, _, name, z = label.split()
        if not stats["wins"] or name in rules:
            continue
        f = Fraction(z)
        expr = dict(constant="1", scale="b[i]", offset="1", noise="r[i]")[name]
        term = f"({expr}*{f.numerator})//{f.denominator}"
        if name in ("offset", "noise"):
            term = "b[i]+(" + term + ")"
        rules[name] = (n, term)
    return rules


def emit(term, at=None):
    target = term if not at else f"({term}) if i in cells else b[i]"
    body = "d=len(b)\n"
    if at:
        f = decode(at, "slots")
        if [x.arg for x in f.args.args] != ["d", "t", "r"] or not isinstance(
            f.body[-1], ast.Return
        ):
            raise ValueError("call shape")
        if sum(isinstance(n, ast.Return) for n in ast.walk(f)) != 1:
            raise ValueError("need one return")
        body += "".join(ast.unparse(x) + "\n" for x in f.body[:-1])
        body += "cells=" + ast.unparse(f.body[-1].value) + "\n"
    body += f"return [{target} for i in range(d)]"
    return ast.unparse(
        decode(
            "def op(b,u,v,r,t):\n" + "\n".join("    " + x for x in body.splitlines()),
            "op",
        )
    )


def address(live):
    ops = rules40()
    evidence = read(HOME40 / "pool.json")
    dev = list(sample40())
    obj = {}
    answers = {} if live else read(HOME40 / "index.json")
    prev = []
    for name, (size, term) in ops.items():
        if size == "all":
            src = emit(term)
            obj[name] = dict(src=src, **assess(dict(left=[src]), dev))
    for j in range(6):
        name = next(k for k, (n, term) in ops.items() if n != "all")
        size, term = ops[name]
        key = "index" + str(j)
        msg = (
            f"From successful trials we inferred the scalar edit {term}, usually changing {size} locations. All {len(evidence)} earlier neural vector attempts struggled against local search. Supply just the missing ADDRESS generator def slots(d,t,r): return a list of {size} different positions to edit in range(d). d=4..192, t=0..30 is step number, r a fresh list of d random integers from -1000 to 1000. Avoid collisions across successive steps. Higher local net wins, few fallback repeats, high win_new are better. "
            + [
                "Use a deterministic schedule.",
                "Invent an alternate traversal.",
                "Try a different starting location.",
                "Vary spacing over time.",
                "Try using two cells instead.",
                "Create a simple permutation.",
            ][j]
            + " Previous scores "
            + json.dumps(prev[-2:], sort_keys=True)
            + ". Return only one function with one return statement at end, max three lines. Only integers + - * // % range, len and lists. Do not call helpers."
        )
        x = request(
            LIVE40 if live else None, answers, key, msg, 468101 + j, 105, 0.18 + j * 0.1
        )
        try:
            src = emit(term, x)
            z = assess(dict(left=[src]), dev)
            obj[key] = dict(src=src, **z)
            prev.append([x[:150], z["summary"]])
        except Exception as e:
            obj[key] = dict(error=type(e).__name__ + " " + str(e)[:50])
            prev.append([x[:150], obj[key]])
        print(key, prev[-1], flush=True)
    put(HOME40 / "index.json", answers)
    put(HOME40 / "integrated.json", obj)


if __name__ == "__main__":
    address(len(sys.argv) > 1)
