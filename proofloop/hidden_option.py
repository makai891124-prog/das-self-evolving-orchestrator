"""Counterfactual retraining when the proposal clouds cannot be inspected."""

from .batch_option import *


def learn():
    result = {}
    for off in (False, True):
        raw = list(retrospective(off))
        data = [r for r in raw if r[0][2] <= 3]
        valid = [r for r in raw if r[0][2] > 3]
        full = read(DIR / "rule.json")[str(off)]["primary"]
        memo = {}
        winner = ()
        rounds = []
        for i in range(3):
            for a in [winner] + [
                tuple(sorted(set(winner) ^ {j})) for j in range(3, 12)
            ]:
                if a not in memo:
                    memo[a] = score(fit(data, a), valid)
            winner = max(sorted(memo), key=lambda a: memo[a])
            rounds.append(dict(axes=winner, validation=memo[winner], tried=len(memo)))
        primary = fit(data, winner)
        fixed = fit(data, winner, True)
        result[str(off)] = dict(
            primary=primary, fixed=fixed, rounds=rounds, full_axes=full["axes"]
        )
        print(off, rounds, primary["nodes"]["(0, 0)"], flush=True)
    put(DIR / "redacted.json", result)
    put(DIR / "hidden_lock.json", seal_hidden())


def seal_hidden():
    return {
        **lock(),
        **{
            p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            for p in (Path(__file__), DIR / "redacted.json")
        },
    }


def test(off, dims):
    saved = read(DIR / "redacted.json")[str(off)]
    p = saved["primary"]
    fixed = saved["fixed"]
    if set(p["axes"]) & {0, 1, 2}:
        raise ValueError("geometry retained")
    rows = {}
    totals = Counter()
    for f, design, rev, idx in stream(off, range(6, 16), dims):
        s, h = run(f, design, rev, p)
        blank, b = run(f, design, rev, p, silent=True)
        immediate, q = run(f, design, rev, fixed)
        if len(q) != 1:
            raise ValueError("early decisions only")
        totals["reviews"] += len(h)
        totals["changed"] += h != b
        totals["reopen"] += len(h) > 1
        totals["first_" + str(sum(h[0]))] += 1
        totals["switch"] += any(
            x > 0 and t > 0 or y > 0 and u > 0 for (x, y), (u, t) in zip(h, h[1:])
        )
        rows[idx, rev] = [h, s, blank, immediate]
    for f, design, rev, (fid, d, s) in stream(off, range(6, 16), dims):
        h = rows[(fid, d, 6 + (s - 5) % 10), rev][0]
        z, path = run(f, design, rev, None, forced=h)
        if h != path:
            raise ValueError("unbalanced work")
        rows[(fid, d, s), rev].append(z)

    def summary(group):
        s, b, immediate, yoked = zip(*(v[1:] for v in group))
        return dict(
            n=len(s),
            mean={
                k: round(sum(v) / len(s), 7)
                for k, v in zip(
                    ("option", "silent", "fixed", "yoked"), (s, b, immediate, yoked)
                )
            },
            wins=sum(a < q for a, q in zip(s, immediate)),
            harms=sum(a > q for a, q in zip(s, immediate)),
        )

    return dict(
        summary=summary(list(rows.values())),
        counts=totals,
        per_function=[
            summary([v for (j, r), v in rows.items() if j[0] == k])
            for k in range(1, 25)
        ],
    )


def verify():
    if read(DIR / "hidden_lock.json") != seal_hidden():
        raise ValueError("drift")
    result = {}
    for off in (False, True):
        for dims in (DIMS, (3, 20)):
            report = test(off, dims)
            result[str((off, dims))] = report
            print(off, dims, report["summary"], report["counts"], flush=True)
    put(DIR / "hidden_result.json", result)


if __name__ == "__main__":
    if sys.argv[1] == "train":
        learn()
    elif sys.argv[1] == "blind":
        verify()
    else:
        raise ValueError("phase")
