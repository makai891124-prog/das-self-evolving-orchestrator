"""Recover field order from rejected policies by testing permutations within recorded pairs."""

from .validate import *
import ast


def evidence():
    source = {}
    for file in ["code", "revise", "search", "validator"]:
        source.update(read(ROOT32 / (file + ".json")))
    return source


@lru_cache(None)
def claim_fn(k):
    return decode(evidence()[k]["text"], "claim" if k.startswith("claim") else "judge")


def recover():
    cases = list(battery())
    seen = set()
    pool = []
    for k in evidence():
        if not k.startswith(("claim", "judge", "refine")):
            continue
        try:
            f = claim_fn(k)
        except Exception:
            continue
        for bits in product((0, 1), repeat=3):
            cols = tuple(i ^ bits[i // 2] for i in range(6))
            key = (ast.dump(f), cols)
            if key in seen:
                continue
            seen.add(key)

            def okay(x):
                return vote(f, [x[i] for i in cols])

            # Stop on the first clear contradiction, or any runtime error.
            try:
                for x in (
                    (-1, 0, 0, 1, 1, 1),
                    (4, 1, 6, 9, 7, 7),
                    (0, 1, 3, 1, 2, 2),
                    (0, 0, 3, 2, 1, 2),
                ):
                    if okay(x) != (x[0] < x[1]):
                        raise ValueError("invalid")
                r = (
                    rate(
                        f,
                        [
                            (
                                tuple(a[i] for i in cols),
                                tuple(b[i] for i in cols),
                                tuple(c[i] for i in cols),
                            )
                            for a, b, c in cases
                        ],
                    )
                    if not sum(bits)
                    else None
                )
                if r is None:
                    # Labels continue to refer to the original ordering.
                    q = Counter()
                    for a, b, c in cases:
                        u, v, w = map(okay, (a, b, c))
                        if not u == v == w:
                            raise ValueError("recode")
                        if a[0] < a[1] and a[4] == a[5] and not w:
                            raise ValueError("miss")
                        if a[0] >= a[1] and a[4] <= a[5] and w:
                            raise ValueError("bad")
                        q["expensive_positive"] += int(a[4] < a[5] and w)
                        q["cheap_win"] += int(a[4] > a[5] and a[1] > a[0] and w)
                    r = dict(errors=0, counts=q)
                if r["errors"]:
                    continue
                pool.append(
                    dict(
                        id=k,
                        columns=cols,
                        edits=sum(bits),
                        expensive=r["counts"]["expensive_positive"],
                        cheap=r["counts"]["cheap_win"],
                    )
                )
            except Exception:
                continue
    pool.sort(key=lambda r: (r["expensive"], -r["cheap"], r["edits"], r["id"]))
    print(len(seen), len(pool), pool[:3])
    if not pool:
        raise ValueError("no usable validator")
    put(
        ROOT32 / "orientation.json",
        dict(candidates=len(seen), valid=pool, selected=pool[0]),
    )


@lru_cache(None)
def gate(a, b, r, s, c, d):
    m = chosen()
    return vote(claim_fn(m["id"]), [(a, b, r, s, c, d)[i] for i in m["columns"]])


@lru_cache(None)
def chosen():
    return read(ROOT32 / "orientation.json")["selected"]


if __name__ == "__main__":
    recover()
