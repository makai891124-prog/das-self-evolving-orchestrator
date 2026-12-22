"""Repair address recurrence using a stable random context when collisions are frequent."""

from .address import *


def retime(live):
    rules = rules40()
    size, term = next((n, expr) for n, expr in rules.values() if n != "all")
    bank = {} if live else read(HOME40 / "recurrence.json")
    dev = list(sample40())
    cur = read(HOME40 / "integrated.json")
    successful = [v for k, v in cur.items() if k.startswith("index") and "trace" in v]
    best = min(successful, key=lambda v: v["summary"]["fallback"])
    status = dict(
        valid=len(successful),
        failed=len(cur) - 1 - len(successful),
        best=best["summary"],
    )
    report = {}
    prefix = []
    for i in range(6):
        msg = (
            "Your earlier addresses gave empty slices or repeated proposals. Observed counts: "
            + json.dumps(status, sort_keys=True)
            + ". Switch to a FIXED starting index j chosen once, then invent an index recurrence using t and d. "
            + [
                "Visit all positions before repeating.",
                "Try a less predictable traversal.",
                "Try a different direction.",
                "Try two indices per step.",
                "Try changing the number of edits occasionally.",
                "Optimize net wins and avoid returning to the same index.",
            ][i]
            + " Previous measurements "
            + json.dumps(prefix[-2:], sort_keys=True)
            + ". One function only: def path(j,t,d): return a LIST of "
            + size
            + " integer addresses to change. 0<=j<d is constant for all steps, d>=4 is dimension, t=0..30 step. Use only integer +,-,*,//,%, if. No calls. One return line. All addresses in [0,d-1]."
        )
        k = "path" + str(i)
        raw = request(
            LIVE40 if live else None, bank, k, msg, 498900 + i, 90, 0.23 + 0.1 * i
        )
        try:
            f = decode(raw, "path")
            if (
                [a.arg for a in f.args.args] != list("jtd")
                or len(f.body) != 1
                or not isinstance(f.body[0], ast.Return)
            ):
                raise ValueError("signature")
            seed = next(
                a.value
                for a in decode(best["src"], "op").body
                if isinstance(a, ast.Assign) and a.targets[0].id == "cells"
            )
            source = (
                "def slots(d,t,r):\n    j=("
                + ast.unparse(seed)
                + ")[0]\n    return "
                + ast.unparse(f.body[0].value)
            )
            src = emit(term, source)
            test = decode(source, "slots")
            for d in [4, 8, 25, 64, 99]:
                vec = seeds(d, 44, 1)[0]
                for t in range(31):
                    a = interpret(test, d, t, list(vec))
                    if not a or not all(type(z) == int and 0 <= z < d for z in a):
                        raise ValueError("bad address")
            z = assess(dict(left=[src], hold=True), dev)
            report[k] = dict(src=src, hold=True, **z)
            prefix.append([raw, z["summary"]])
        except Exception as e:
            report[k] = dict(error=type(e).__name__ + " " + str(e)[:60])
            prefix.append([raw, report[k]])
        print(k, prefix[-1], flush=True)
    put(HOME40 / "recurrence.json", bank)
    put(HOME40 / "paths.json", report)


if __name__ == "__main__":
    retime(len(sys.argv) > 1)
