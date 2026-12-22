"""Physical fork at 52. Only recorded 49..52 prefixes can reach the router."""

from .council import *
from ..branch47 import confirm as old
from ..query47 import blind as base
from .. import review47 as A, retest47 as B, panels47, reserve47, reserve46
import gzip


@lru_cache(None)
def templates():
    return [z["src"] for z in read(HERE / "proposals.json")["programs"]]


def prepare(tape, route, state=None):
    if state is None:
        state = base.start(tape, route)
    pay, n, law, f, r, pts, x = state
    path = pay
    for _ in range(3):
        path += (buy(tape, base.move(tape, path, state, 0)),)
    points, miss = read_modes(tape, path, n, law, f, r)
    sig = []
    if x and points[0] != points[1]:
        sig = old.signal(path, state, points, miss)
        assert len(sig) == 321
    return state, path, points[:2], sig


def expand(s):
    rr = tuple(s[279 + 14 * i] for i in range(3))
    p = tuple(s[93 + j] for j in (29, 38, 30, 39))
    return s + [execute(src, rr, p) for src in templates()]


def finish(tape, state, path, points, a):
    z = points[int(a == 1)]
    path += (buy(tape, z),)
    z = points[1] if a == 2 else base.move(tape, path, state, 0)
    path += (buy(tape, z),)
    v.query_meter(tape.row, 54 - len(tape.start))
    assert len(set(x for _, x in path)) == len(path) == 54
    return path


def compare(V):
    return [[v.diff(a, b) for b in V] for a in V]


def audit(tape, state, path, points):
    assert points[0] != points[1]
    tape.obj.reset()
    cache = {}

    def ask(z):
        if z not in cache:
            cache[z] = buy(tape, z)
        return cache[z]

    stages = [v.view(path)]
    for z in points:
        tmp = path + (ask(z),)
        stages.extend(
            [v.view(tmp), v.view(tmp + (ask(base.move(tape, tmp, state, 0)),))]
        )
    stages.append(min(stages[1], stages[3]))
    v.query_meter(tape.row, len(cache))
    ends = [stages[i] for i in (2, 4, 5)]
    return stages, ends, len(cache)


def collect(job):
    st, t, b, folder = job
    panel, root = [(reserve46, base.B.Q), (panels47, A.Q), (reserve47, B.Q)][st]
    doc = read(root / f"{t}{b}.json")
    rows = []
    for (tag, key, i, j, bare), tape in episodes(panel, t, b):
        for arm, route in [("cut", 0), ("bare", 1)] if bare else [("main", 0)]:
            rec = doc[key][4 * i + j][arm]
            if st == 2:
                if "2" not in rec["sig"]:
                    continue
            elif not rec["x" if st else "root"]:
                continue
            state, path, pts, sig = prepare(tape, route)
            if not sig:
                continue
            v.query_meter(tape.row, 52 - len(tape.start))
            if st == 2:
                assert sig == rec["sig"]["2"]
            stages, ends, calls = audit(tape, state, path, pts)
            y = v.diff(ends[1], ends[0])
            if st == 2:
                assert y == -rec["guard"]["late"]
            if st == 1:
                assert y == rec["y"][2]
            if st == 0:
                assert y == base.A.value(int(rec["win"], 16), int(rec["loss"], 16), 4)
            rows.append(
                dict(
                    idx=[st, t, key, i, j, arm], s=sig, rel=compare(stages), calls=calls
                )
            )
    name = f"{st}_{t}{b}"
    with gzip.open(folder / (name + ".gz"), "wt", encoding="utf8") as fp:
        json.dump(rows, fp, separators=(",", ":"))
    print("WORLD48", name, len(rows), flush=True)
    return dict(name=name, n=len(rows), sha=digest(rows))


def assemble(folder):
    folder.mkdir(exist_ok=True, parents=True)
    data = parallel(
        collect,
        [
            (st, t, b, folder)
            for st, p in enumerate((reserve46, panels47, reserve47))
            for t in p.SIZES
            for b in range(2)
        ],
    )
    put(HERE / "index.json", data)


def history(folder):
    rows = []
    for item in read(HERE / "index.json"):
        with gzip.open(folder / (item["name"] + ".gz"), "rt", encoding="utf8") as f:
            a = json.load(f)
        assert digest(a) == item["sha"]
        rows += a
    return rows


if __name__ == "__main__":
    assemble(Path(sys.argv[1]))
