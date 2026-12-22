"""Post-hoc upper bound on erasing the influence of any subset of trials at the old pivot."""

from .recall44.stream import *
from .recall44.blind import live


def investigate(job):
    tag, b = job
    losses = read(SRC / "expiry44.json")["losses"]
    expected = {
        tuple(x["key"]): x
        for x in losses
        if x["at_pivot"] == -1 and x["key"][0] == tag and int(x["key"][1][0]) == b
    }
    if not expected:
        return []
    data = []
    for idx, tape, path, n, d, f, oldr in old(tag, b, True):
        key = tuple(idx[:-1])
        if key not in expected:
            continue
        case = expected.pop(key)
        c = case["pivot"]
        assert n == case["n"] and c == 49
        ref = v.Rich(tape).run(d["p"], d["q"])[0]
        prefix = path[:c]

        def run(action, keep):
            out, k = finish(tape, prefix, n, f, action, keep)
            return [v.diff(v.view(out), ref), k]

        raw = []
        for keep in itertools.product((1, 0), repeat=c - n):
            grid = [run(l, keep) for l in range(4)]
            raw.append(dict(keep=list(keep), grid=grid))
        assert max(s for s, _ in raw[0]["grid"]) == -1
        assert [z for z, _ in raw[0]["grid"]] == next(
            r["results"] for r in case["records"] if r["c"] == c
        )
        ranked = sorted(raw, key=lambda d: -sum(d["keep"]))
        probes = signs(prefix, n)
        trained = []
        for expr, l in options()[4:6]:
            keep = mask(expr, probes)
            trained.append(
                next(x["grid"][l][0] for x in raw if tuple(x["keep"]) == keep)
            )
        actual, when = live(tape, 0)
        data.append(
            dict(
                key=list(key),
                n=n,
                trial=list(probes),
                trained=trained,
                actual=v.diff(v.view(actual), ref),
                when=when,
                raw=ranked,
            )
        )
    assert not expected
    return data


def analyze(data):
    def best(row, condition):
        return max(
            [
                z
                for i, r in enumerate(row["raw"])
                for j, (z, f) in enumerate(r["grid"])
                if condition(r, j, f)
            ]
            + [-1]
        )

    before = []
    for r in data:
        assert (
            len(r["raw"])
            == len({tuple(t["keep"]) for t in r["raw"]})
            == 2 ** (49 - r["n"])
        )
        assert all(len(q["grid"]) == 4 for q in r["raw"])
        assert all(u == -1 for u, k in r["raw"][0]["grid"])
        ans = best(r, lambda t, j, f: True)
        first = next(x for x in r["raw"] if any(z == ans for z, _ in x["grid"]))
        keep = first["keep"]
        before.append(
            dict(
                best=ans,
                clean=best(r, lambda t, j, f: f == 0),
                clear=best(r, lambda t, j, f: not any(t["keep"])),
                minimum=len(keep) - sum(keep),
                learned=max(r["trained"]),
                actual=r["actual"],
                without_hiding_improvement=best(
                    r,
                    lambda t, j, f: all(
                        g >= 0 or k for g, k in zip(r["trial"], t["keep"])
                    ),
                ),
            )
        )
    return dict(
        calls=sum(len(r["raw"]) * 4 * 5 for r in data),
        n=len(data),
        at_pivot={
            k: archive.count(d[k] for d in before) for k in before[0] if k != "minimum"
        },
        costs=dict(Counter(str(z["minimum"]) for z in before if z["best"] >= 0)),
    )


if __name__ == "__main__":
    data = [z for block in parallel(investigate, JOBS) for z in block]
    assert len(data) == 23
    metrics = analyze(data)
    print(metrics)
    put(SRC / "escape44.json", dict(metrics=metrics, data=data))
