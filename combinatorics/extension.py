"""Extend via independent dancing links. Check every edge, then every pair on the open boundary."""

from .rectangles import *
from .transversal import analyze
from proofloop.observe.journal import put


def normalize(q, r):
    u = q[r * 10 :] + q[: r * 10]
    return tuple(u[:10].index(x) for x in u)


def kind(a, c):
    return len({x for x, y in zip(a, c) if x != y})


def extend(g, extra):
    sq = [tuple(map(int, s)) for s in extra["digits"]]
    known = list(map(tuple, g["squares"]))
    if sq[: len(known)] != known:
        raise ValueError("v19 mismatch")
    rows = g["profile"] + extra["new"]
    nb = [set() for _ in sq]
    for i, r in enumerate(rows):
        adj = r["adjacent"]
        if len(set(adj)) != len(adj) or r["depth"] > 23:
            raise ValueError("depth")
        for j in adj:
            if check([sq[i], sq[i], sq[j]]) != 10 or pairs(sq[i], sq[j]) != 100:
                raise ArithmeticError("bad edge")
            nb[i].add(j)
            nb[j].add(i)
        r.update(
            resolutions=len(adj),
            compatible=sum(pairs(sq[j], sq[k]) == 100 for j, k in combinations(adj, 2)),
        )
    summary = validate(dict(squares=sq, profile=rows), 23)
    if any(
        pairs(sq[i], sq[j]) == 100
        for i, j in combinations(range(len(rows), len(sq)), 2)
    ):
        raise ValueError("frontier crosslinks")
    law = mine()[0]
    hist = Counter()
    parity = Counter()
    rings = {}
    misses = {}
    contacts = set()

    def witness(path, r):
        return dict(
            path=path,
            digits=["".join(map(str, sq[j])) for j in path],
            diagonal=[pairs(sq[i], sq[j]) for i, j in zip(path, path[2:])],
            lines=[rows[i]["lines"] for i in path],
            **r
        )

    for path in paths(nb):
        a, b, c, d = (sq[i] for i in path)
        r = relation(a, b, c, d, law)
        missed = r["missing"]
        m = len(r["active"])
        hist[missed] += 1
        if kind(a, c) == kind(b, d) == 2:
            parity[m, missed] += 1
            if missed != 2 * (m % 2) or max(pairs(a, c), pairs(b, d)) > 12:
                raise ValueError("two-symbol lemma")
        if not missed:
            key = tuple(sorted(path))
            if key not in rings:
                contacts.update(key)
                z = witness(path, r)
                z["rotations"] = [
                    len(
                        relation(*(normalize(u, h) for u in (a, b, c, d)), law)[
                            "active"
                        ]
                    )
                    for h in range(10)
                ]
                rings[key] = z
        if missed and m == 1 and max(path) < len(rows):
            misses.setdefault(m, witness(path, r))
    if len(rings) != summary["cycles"]:
        raise ValueError("more cycle basis elements than disjoint squares")
    for i in contacts:
        p, mates = analyze(sq[i])
        if p["lines"] != rows[i]["lines"] or set(mates) != {sq[j] for j in nb[i]}:
            raise ValueError("recheck")
    wedge = Counter(pairs(sq[i], sq[j]) for b in nb for i, j in combinations(b, 2))
    return dict(
        summary=summary,
        paths=sum(hist.values()),
        missing=hist,
        trianglesByScore=wedge,
        parity={str(k): n for k, n in sorted(parity.items())},
        one=misses[1],
        cycles=list(rings.values()),
    )


if __name__ == "__main__":
    data = extend(
        *(json.loads(Path(p).read_text(encoding="utf-8-sig")) for p in sys.argv[1:])
    )
    put(HERE / "extension.json", data)
    print(data["summary"], data["parity"], data["paths"], flush=True)
