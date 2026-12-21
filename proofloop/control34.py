"""Prospective direction controls on later instances, after the main results.

Match absolute displacement on every coordinate. At a boundary an outward
move may be impossible. Retain zeros, reflect an impossible direction inward.
Use one predetermined random sign stream, with a second deterministic rival
reversing all signs. Each comparator has exactly the same query budget.
"""

from .rejoin.blind import *
from .rejoin import learn as training
from random import Random


def matched(q, move, rng):
    mag = [abs(y - x) for x, y in zip(q, move, strict=True)]
    choices = []
    for flip in (False, True):
        z = []
        for x, v, d in zip(q, move, mag):
            delta = x - v if flip else rng.choice([-d, d])
            z.append(x + delta if abs(x + delta) <= 1000 else x - delta)
        if any(abs(x - y) != d or abs(y) > 1000 for x, y, d in zip(q, z, mag)):
            raise ValueError("scale drift")
        choices.append(z)
    return choices


def test(tag, cache):
    if read(HOME / "freeze.json") != seal34() or tag not in TAGS:
        raise ValueError("drift")
    study = read(HOME / "induced.json")
    fn = programs()[study["policy"]["selected"]]
    f = policies()[0]
    data = {}
    for batch, off in product([2, 3], [False, True]):
        records = []
        for family, u, h, series, _ in fresh(tag, batch, off, cache):
            prior = play(f, h, None, 0, False)[0]
            for c, group in enumerate(series):
                for t, r in enumerate(group):
                    a = plan(prefix(r, prior))["v31"]
                    base = roll(f, r, prior, ["", a, a])["loss"]
                    logged = []

                    def capture(fun, q):
                        z = vector(fun, q)
                        logged.append((q, z))
                        return z

                    with override.object(training, "vector", capture):
                        value = play31(f, r, prior, a, fn)
                    ((q, z),) = logged
                    seed = (
                        59100000
                        + batch * 100000
                        + TAGS.index(tag) * 10000
                        + len(records)
                    )
                    row = dict(
                        family=family,
                        variant=u,
                        regime=c,
                        t=t,
                        base=diff(value, base),
                        changed=int(q != z),
                    )
                    for name, d in zip(
                        ["random", "reverse"], matched(q, z, Random(seed))
                    ):

                        def substitute(fun, x):
                            if x != q:
                                raise ValueError("different start")
                            return d

                        with override.object(training, "vector", substitute):
                            score = play31(f, r, prior, a, fn)
                        row[name] = diff(value, score)
                        row[name + "_base"] = diff(score, base)
                        row[name + "_different"] = int(z != d)
                    records.append(row)
        group = {
            k: old.count(z[k] for z in records)
            for k in ["base", "random", "reverse", "random_base", "reverse_base"]
        }
        data[str(batch) + "_" + str(off)] = dict(score=group, records=records)
        print(tag, batch, off, group, flush=True)
    put(HOME.parent / ("control34_" + tag + ".json"), data)


if __name__ == "__main__":
    test(sys.argv[1], Path(sys.argv[2]))
