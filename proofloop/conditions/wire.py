"""Reuse comparisons from failed validators by searching over field connections."""

from .laws import *
from itertools import permutations
from copy import deepcopy


def skeletons():
    seen = set()
    for k, entry in read(ROOT31 / "episode.json").items():
        try:
            f = decode(entry["text"], "allow")
        except Exception:
            continue
        for node in ast.walk(f):
            if not isinstance(node, ast.Compare):
                continue
            fields = [x for x in ast.walk(node) if isinstance(x, ast.Subscript)]
            if not 2 <= len(fields) <= 4:
                continue
            for p in permutations(range(6), len(fields)):
                m = deepcopy(node)
                for v, i in zip(
                    (v for v in ast.walk(m) if isinstance(v, ast.Subscript)), p
                ):
                    v.value = ast.Name(id="AB"[i // 3], ctx=ast.Load())
                    v.slice = ast.Constant(i % 3)
                expr = ast.unparse(m)
                if expr not in seen:
                    seen.add(expr)
                    yield k, expr


def fix():
    # Test unanimous improvement and no harm under arbitrary tie counts.
    # Test rejection under reversal. These are outside the proposal mechanism.
    passed = {}
    total = 0
    for src, expr in skeletons():
        total += 1
        try:
            f = decode("def allow(A,B):\n    return " + expr, "allow")

            def good(a, b):
                return interpret(f, a, b) is True

            if not all(
                good(a, b)
                for a, b in [
                    ([1, 0, 7], [0, 0, 3]),
                    ([0, 0, 5], [1, 0, 9]),
                    ([3, 0, 0], [2, 0, 0]),
                ]
            ):
                continue
            if any(
                good([0, i, j], [0, k, l]) for i, j, k, l in product((0, 4), repeat=4)
            ):
                continue
            if any(
                good([i, j, 0], [k, l, 0]) and good([j, i, 0], [l, k, 0])
                for i, j, k, l in product(range(3), repeat=4)
            ):
                continue
            fingerprint = tuple(
                good([i, j, 0], [k, l, 0]) for i, j, k, l in product(range(3), repeat=4)
            )
            passed.setdefault(fingerprint, (src, expr))
        except Exception:
            continue
    return total, list(passed.values())


def rebuild():
    total, survivors = fix()
    rr = rows()
    values = {
        k: tuple(value(k, r["x"]) for r in rr)
        for k in bank()
        if bank()[k][0] != "check"
    }
    scores = []
    for src, expr in survivors:
        f = decode("def allow(A,B):\n    return " + expr, "allow")

        @lru_cache(None)
        def check2(a, b):
            return interpret(f, list(a), list(b))

        def custom(a, b):
            return check2(count3(a), count3(b))

        for keys, menu, _ in candidates(rr, values, [src]):
            cv = {}
            for domain in sorted({r["domain"] for r in rr}):
                train = [i for i, r in enumerate(rr) if r["domain"] != domain]
                m = fit(rr, values, train, keys, menu, expr, custom)
                z = []
                for i, r in enumerate(rr):
                    if r["domain"] == domain:
                        a = m["leaves"].get(signature(values, i, keys), r["base"])
                        z.append(diff(r["loss"][a], r["loss"][r["base"]]))
                cv[domain] = count3(z)
            rates = [(w - l) / (w + l + t) for w, l, t in cv.values()]
            scores.append(
                dict(
                    source=src,
                    policy=fit(rr, values, range(len(rr)), keys, menu, expr, custom),
                    cv=cv,
                    avg=round(mean(rates), 7),
                    worst=round(min(rates), 7),
                )
            )
    scores.sort(
        key=lambda t: (
            -t["avg"],
            -t["worst"],
            len(t["policy"]["keys"]),
            not t["policy"]["menu"],
            str(t["policy"]["keys"]),
        )
    )
    print(total, survivors, scores[:1])
    chosen = scores[0]["policy"] if scores else read(ROOT31 / "result.json")["selected"]
    put(
        ROOT31 / "repair.json",
        dict(
            trials=total,
            survivors=survivors,
            selected=chosen,
            top=scores[:12],
            no_splits=next((p for p in scores if not p["policy"]["keys"]), None),
        ),
    )


if __name__ == "__main__":
    rebuild()
