"""Exact acceleration of the seven already published v40 words. No new point generator."""

from ..moves40.blind import *
from ..moves40 import blind as last
from ..review40 import review40
from collections import defaultdict

HOME41 = Path(__file__).parent
LIVE41 = LIVE40.parent / "scope-v41"


@lru_cache(None)
def lex():
    return vocab()


def default(a):
    return 0 if extract(a).get("corners1") else 1


class Tape:
    def __init__(self, r, start, seed):
        self.row = r
        self.obj = r[3]
        self.tag = r[0]
        self.start = start
        self.seed = seed
        self.d = len(start[0][1])
        self.vectors = seeds(self.d, seed, 54 - len(start))
        self.j = [v.index(max(v)) for v in self.vectors]
        self.default = default(start)
        self.memo = {}

    def menu(self, a, t, check=False):
        # Compiled algebra of frozen programs, including clipping BEFORE the second edit.
        b = min(a, key=lambda p: p[0])[1]
        w = rankvec(b)
        d = self.d
        r = self.vectors[t]
        j, q = self.j[0], self.j[t]

        def edit(x, k):
            z = list(x)
            z[k] = -z[k]
            return z

        x = edit(w, (j + t - 1) % d)
        y = [min(1000, max(-1000, v + e // 5)) for v, e in zip(w, r)]
        z = edit(w, (j + t * (t // 10 + 1) - 1) % d)
        h = edit(x, j) if signal(lex()[3]["clock"], a, t) else x
        other = edit(w, q)
        vals = [x, y, z, h, edit(y, q), other, edit(other, (q + t - 1) % d)]
        points = [key(self.tag, [e / 200 for e in u]) for u in vals]
        if check:
            ref = [
                apply40(
                    code, a, self.vectors[0] if code.get("hold") else r, t, self.tag
                )
                for code in lex()
            ]
            assert ref == points
        return points

    def replace(self, a, t):
        seen = {x for _, x in a}
        rv = self.vectors[t]
        z = propose("random", a, rv, t, self.tag)
        for j in range(12):
            if z not in seen:
                return z
            z = propose(
                "random",
                a,
                seeds(self.d, self.seed + 91000 + 100 * t + j, 1)[0],
                t,
                self.tag,
            )
        assert z not in seen
        return z

    def paid(self, select, check=False, save=False):
        self.obj.reset()
        a = list(self.start)
        log = []
        seen = {x for y, x in a}
        for t in range(len(self.vectors)):
            points = self.menu(a, t, check and (t == 0 or t + 1 == len(self.vectors)))
            options = [z if z not in seen else None for z in points]
            k = select(a, t, options) if callable(select) else select
            assert 0 <= k < 7
            x = options[k]
            if x is None:
                x = self.replace(a, t)
            val, y = self.obj.buy(list(x))
            assert tuple(y) == x and x not in seen and np.isfinite(val)
            if save:
                log.append((k, options[k] is None, val < view(a) - 1e-9))
            a.append((val, x))
            seen.add(x)
        assert len(a) == len(seen) == 54
        query_meter(self.row, len(a) - len(self.start))
        return tuple(a), log


def old_cases(tag, batch, off, flip=False):
    f = policies()[0]
    entries = read(HOME40 / (tag + str(batch) + ".json"))[
        f"{batch}_{int(off)}_{int(flip)}"
    ]
    for i, task, seed in inputs40(tag, batch, off, flip):
        p = play(f, task(0, 0), None, 0, False)[0]
        for j in range(4):
            r = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
            start = base(f, p, r, fixed())[1]
            obs = entries[4 * i + j]
            assert len(start) == obs["prefix"]
            yield (tag, batch, int(off), i, j), Tape(r[0], start, seed + 800 + j), obs


def revisit(tag):
    rows = []
    for batch, off in product([0, 1], [False, True]):
        for idx, tape, row in old_cases(tag, batch, off):
            baseval = view(extend(tape.row, tape.start, "near", tape.seed)[0])
            hist = [tape.paid(k, check=k == 0)[0] for k in range(7)]
            loss = list(map(view, hist))
            z = loss[row["pick"]]
            assert [diff(z, x) for x in loss] == [
                row["delta"]["c" + str(k)] for k in range(7)
            ]
            assert diff(z, baseval) == row["delta"]["local"]
            assert diff(min(loss), baseval) == row["oracle"]
            # Fix the historical local reference in all alternate-tape trials.
            decision = row["delta"]["local"]
            gains = [diff(baseval, x) for x in loss]
            wins = [k for k, v in enumerate(gains) if v == -1]
            changes = []
            if decision < 0:
                for q in [1, 2]:
                    alt = Tape(tape.row, tape.start, tape.seed + q * 30000000)
                    y = [view(alt.paid(k)[0]) for k in range(7)]
                    changes.append([diff(v, baseval) for v in y])
            rows.append(
                dict(
                    idx=idx,
                    old=decision,
                    pick=row["pick"],
                    upper=row["oracle"],
                    result=[-v for v in gains],
                    tapes=changes,
                    prefix=digest([(float(v), x) for v, x in tape.start]),
                    features=digest(extract(tape.start)),
                    simple=tape.default,
                    winners=wins,
                )
            )
    print(tag, len(rows), flush=True)
    return rows


def diagnose41():
    assert last.freeze40() == read(HOME40 / "seal.json")
    assert review40() == read(SRC / "review40.json")
    with ProcessPoolExecutor(max_workers=5) as pool:
        rows = [r for group in pool.map(revisit, AREAS) for r in group]
    out = {}
    for name in ("simple", "features", "prefix"):
        groups = defaultdict(list)
        for r in rows:
            if r["winners"]:
                groups[r[name]].append(r)
        blocked = []
        for group in groups.values():
            if not set.intersection(*(set(r["winners"]) for r in group)):
                blocked.append(group)
        out[name] = dict(
            conflicts=len(blocked),
            items=sum(map(len, blocked)),
            losses=sum(r["old"] < 0 for group in blocked for r in group),
            example=[r["idx"] for r in min(blocked, key=len)] if blocked else [],
        )
    c = Counter()
    losses = []
    for r in rows:
        if r["old"] >= 0:
            continue
        key = {1: "beat", 0: "tie", -1: "lose"}[r["upper"]]
        c[key] += 1
        c[key + "_simple_wins"] += int(r["simple"] in r["winners"])
        c[key + "_other_tape_wins"] += int(any(max(v) > 0 for v in r["tapes"]))
        c[key + "_same_word_wins"] += int(any(v[r["pick"]] > 0 for v in r["tapes"]))
        conflict = any(
            max(v) > 0 and r["winners"] and all(v[i] < 1 for i in r["winners"])
            for v in r["tapes"]
        )
        c[key + "_conflict"] += int(conflict)
        losses.append(r)
    assert [c[k] for k in ("beat", "tie", "lose")] == [166, 29, 157]
    print(c, out, flush=True)
    put(HOME41 / "losses.json", losses)
    put(HOME41 / "diagnosis.json", dict(stats=c, collisions=out))


if __name__ == "__main__":
    diagnose41()
