"""Discover decision sites by agreement of proposed physical actions."""

from ..query47.learn import *
from ..query47 import blind as first
from .. import review47, panels47

ROOT = Path(__file__).parent
WORDS = ((0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 1, 0))


def signal(path, state, points, miss):
    pay, n, law, f, r, pts, x = state
    b = fields(r, law, sense(path, points, miss))
    delta = [a - c for a, c in zip(b, x)]
    stream = [measurements(r, response(pay, n, p)) for p in path[49:]]
    return x + b + delta + [z for block in stream for z in block]


def walk(tape, state, rules):
    path = state[0]
    alive = list(range(3)) if state[-1] else [0]
    log = []
    while len(path) < 54:
        pay, n, law, f, r, pts, x = state
        t = len(path) - 49
        points, miss = read_modes(tape, path, n, law, f, r)
        options = {}
        for i in alive:
            options.setdefault(points[WORDS[i][t]], []).append(i)
        if len(options) > 1:
            assert len(options) == 2 and 0 in alive
            # All comparisons happen before buying the first distinguishing point.
            alt = next(i for i in alive if points[WORDS[i][t]] != points[0])
            values = signal(path, state, points, miss)
            answer = choose(rules[str(alt)], values)
            z = points[WORDS[alt][t]] if answer else points[0]
            log.append(dict(t=t, alt=alt, features=values, selected=answer))
        else:
            z = next(iter(options))
        alive = options[z]
        path += (buy(tape, z),)
    assert len(set(z for y, z in path)) == len(path) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    return path, log, alive[0]


def sample(job):
    st, tag, batch, folder = job
    panel, root = ((reserve46, B.Q), (panels47, HERE))[st]
    doc = read(root / f"{tag}{batch}.json")
    rows = []
    for (t, k, i, j, bare), tape in episodes(panel, tag, batch):
        for arm, route in [("cut", 0), ("bare", 1)] if bare else [("main", 0)]:
            rec = doc[k][i * 4 + j][arm]
            x = rec["x" if st else "root"]
            if not x:
                continue
            state = start(tape, route)
            assert state[-1] == x
            path, log, sel = walk(tape, state, {"1": [0], "2": [0]})
            y = (
                rec["y"][:3]
                if st
                else [
                    A.value(int(rec["win"], 16), int(rec["loss"], 16), c)
                    for c in (0, 256, 4)
                ]
            )
            sig = {str(z["alt"]): z["features"] for z in log}
            assert sel == 0 and all(str(i) in sig or not y[i] for i in [1, 2])
            if sig:
                rows.append(dict(idx=[st, t, k, i, j, arm], sig=sig, y=y))
    name = f"{st}_{tag}{batch}"
    with gzip.open(folder / (name + ".gz"), "wt", encoding="utf8") as fp:
        json.dump(rows, fp, separators=(",", ":"))
    print("FORK47", name, len(rows), flush=True)
    return dict(name=name, n=len(rows), sha=digest(rows))


def build(folder):
    folder.mkdir(exist_ok=True, parents=True)
    data = parallel(
        sample,
        [
            (s, t, b, folder)
            for s, p in enumerate((reserve46, panels47))
            for t in p.SIZES
            for b in (0, 1)
        ],
    )
    put(ROOT / "index.json", data)


if __name__ == "__main__":
    build(Path(sys.argv[1]))
