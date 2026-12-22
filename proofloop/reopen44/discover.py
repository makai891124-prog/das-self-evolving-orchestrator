"""Induce projections directly from complete old outcome tables, then learn to abstain."""

from ..recall44.respond import *
from ..recall44 import blind as first
from ..recall44.world import HERE as DEV

HERE = Path(__file__).parent


def columns(s):
    # The comparison language acts on the ordinal sequence only. No reference to task or feature IDs.
    n = len(s)
    return [
        [
            x,
            i,
            n - 1 - i,
            abs(x),
            s[i - 1] if i else 0,
            s[i + 1] if i + 1 < n else 0,
            min(s[: i + 1]),
            min(s[i:]),
            max(s[: i + 1]),
            max(s[i:]),
            min(s),
            max(s),
            sum(z < x for z in s),
            sum(z > x for z in s),
            0,
            1,
            n,
        ]
        for i, x in enumerate(s)
    ]


def project(s, code):
    a, b = code
    return tuple(int(row[a] <= row[b]) for row in columns(s))


def synthesize(cases):
    w = len(columns([0])[0])
    unique = {}
    for a in range(w):
        for b in range(w):
            if a == b:
                continue
            m = tuple(project(r["trial"], [a, b]) for r in cases)
            unique.setdefault(m, [a, b])
    pool = []
    for m, prog in unique.items():
        tables = [
            next(x["grid"] for x in r["raw"] if tuple(x["keep"]) == u)
            for r, u in zip(cases, m)
        ]
        for law in range(4):
            score = [p[law][0] for p in tables]
            if max(score) < 0:
                continue
            pool.append(
                dict(
                    prog=prog,
                    law=law,
                    results=score,
                    drop=sum(len(t) - sum(t) for t in m),
                )
            )
    opened = set()
    chosen = []
    while True:

        def gain(r):
            outcomes = [z for k, z in enumerate(r["results"]) if k not in opened]
            return outcomes.count(1), outcomes.count(0), -r["drop"]

        if not pool:
            break
        best = max(pool, key=gain)
        if sum(gain(best)[:2]) == 0:
            break
        chosen.append(best)
        opened.update(i for i, z in enumerate(best["results"]) if z >= 0)
        pool.remove(best)
    return dict(
        programs=chosen,
        distinct=len(unique),
        designs=w * (w - 1),
        recoverable=len(opened),
        any_win=sum(
            any(q["results"][i] > 0 for q in chosen) for i in range(len(cases))
        ),
    )


def seen(r):
    return tuple(r["key"][:1] + [r["key"][1][0], r["key"][2]])


def invent():
    rows = read(SRC / "escape44.json")["data"]
    ans = synthesize(rows)
    # Leave all sibling variants of the held group out and repeat synthesis.
    test = []
    for r in rows:
        offer = synthesize([x for x in rows if seen(x) != seen(r)])["programs"]
        z = [
            next(
                x["grid"][o["law"]][0]
                for x in r["raw"]
                if tuple(x["keep"]) == project(r["trial"], o["prog"])
            )
            for o in offer
        ]
        test.append(max(z + [-1]))
    ans.update(held_upper=archive.count(test))
    put(HERE / "programs.json", ans)
    print("COVER44", ans, flush=True)


@lru_cache(None)
def offers():
    return read(HERE / "programs.json")["programs"]


def state(path, n, d):
    x = context(path, n, start_columns(path, n, d))
    s = signs(path, n)
    for o in offers():
        m = project(s, o["prog"])
        kept = [z for z, k in zip(s, m) if k]
        x.extend(
            [
                sum(m),
                len(m) - sum(m),
                min([0] + kept),
                int(min([0] + kept) > min([0] + list(s))),
            ]
        )
    return x


def trial(tape, path, n, f):
    full = (1,) * (49 - n)
    assert 0 < len(full) < 12
    s = signs(path, n)
    before = {}
    after = []
    for o in offers():
        law = o["law"]
        keep = project(s, o["prog"])
        if law not in before:
            before[law] = v.view(finish(tape, path, n, f, law, full)[0])
        y = (
            before[law]
            if keep == full
            else v.view(finish(tape, path, n, f, law, keep)[0])
        )
        after.append((y, before[law], len(s) - sum(keep)))
    return after


def gather(job):
    rows = []
    exc = {seen(r) for r in read(SRC / "escape44.json")["data"]}
    for idx, tape, path, n, d, f, r in old(*job):
        if (idx[0], idx[1][0], idx[2]) in exc:
            continue
        x = state(path[:49], n, d)
        a = trial(tape, path[:49], n, f)
        oldscore = v.view(path)
        rows.append(
            dict(
                idx=idx,
                x=x,
                u=[0] + [v.diff(y, oldscore) for y, b, h in a],
                change=[0] + [v.diff(y, b) for y, b, h in a],
            )
        )
    print("GUARD44", job, len(rows), flush=True)
    return rows


def guard(rows):
    X = np.array([r["x"] for r in rows])
    Y = np.array([r["u"] for r in rows])
    D = np.array([r["change"] for r in rows])
    folds = np.array([split(r) for r in rows])
    current = [0]
    log = []
    for k in range(5):
        test = np.flatnonzero(folds == k)
        a = [ballot(current, X[i]) for i in test]
        observed = archive.count(Y[i, j] for i, j in zip(test, a))
        real = archive.count(D[i, j] for i, j in zip(test, a))
        build = folds <= k
        # Equal weight for utility vs old and direct effect vs the same law with full visibility.
        current = v.fit43(X[build], (Y + D)[build], list(range(X.shape[1])))
        log.append(
            dict(
                n=int(build.sum()),
                before=observed,
                paired=real,
                acted=sum(j != 0 for j in a),
                model=current,
            )
        )
        print("REFIT44", k, observed, real, flush=True)
    return dict(n=len(rows), sha=digest(rows), log=log)


if __name__ == "__main__":
    invent()
    rows = [r for group in parallel(gather, JOBS) for r in group]
    put(HERE / "guard.json", guard(rows))
