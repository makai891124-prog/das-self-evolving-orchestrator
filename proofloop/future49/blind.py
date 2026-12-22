"""Deploy before counterfactual expansion. Replay by paid point identifiers."""

from .repair import *
from ..option48 import blind as previous
from .. import panels49 as panel
from hashlib import sha256

SRC = HERE.parent
REFERENCES = ("v48", "stump", "local", "retry")


def seal():
    assert previous.seal() == read(previous.HOME / "seal.json")
    files = [p for p in HERE.iterdir() if p.suffix in (".py", ".md")]
    files += [
        HERE / (x + ".json")
        for x in (
            "assets",
            "sources",
            "advice",
            "signals",
            "index",
            "updates",
            "repairs",
        )
    ]
    files += [SRC / "panels49.py", SRC / "panels49.md", previous.HOME / "seal.json"]
    return {
        p.relative_to(SRC).as_posix(): sha256(
            p.read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
        for p in sorted(files)
    }


@lru_cache(None)
def policy():
    return read(HERE / "repairs.json")[-1]


def execute(tape, route, controller):
    state, pay, opts, x = init(tape, route)
    ab, s, l, r = controller(x)
    pay += (w.buy(tape, opts[ab // 4]),)
    mid = actions(tape, pay, state)[0]
    pay += (w.buy(tape, mid[ab % 4]),)
    observation = observe(pay, mid)
    selected = r if bits(tuple(observation))[s] else l
    pts = last(tape, pay, state, mid)
    pay += (w.buy(tape, pts[selected]),)
    assert len(pay) == len(set(z for _, z in pay)) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    return (v.view(pay), 8 * ab + selected, observation, x)


def references(tape, route):
    rule = previous.library()[-1]["models"]["active"]["rule"]
    old = v.view(previous.live(tape, route, rule)[0])
    stump = v.Rich(tape).run(0, lambda z, _: v.base42(z))[0]
    local = v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0])
    v.query_meter(tape.row, 54 - len(tape.start))
    return [old, stump, local, v.retry(tape.row, tape.start, tape.seed)]


def score(tape, route, routes):
    first = [execute(tape, route, ctrl) for ctrl in routes]
    rivals = references(tape, route)
    row, ends = explore(tape, route)
    for y, j, obs, x in first:
        assert ends[j] == y and row["x"] == x and row["obs"][j // 8] == obs
    # Save a common ordinal scale, not the values or any unpaid observations to disk for use in deployment.
    rank = codes(ends + rivals)
    row.update(
        scores=rank[:128], reference=rank[128:], actual=[j for _, j, _, _ in first]
    )
    return row, first[0][0]


def controllers():
    obj = policy()
    return [lambda x: label(obj, x), lambda x: obj["models"]["project"]]


def collect(panel, tag, batch, location, make, stamp):
    table = {}
    ctrl = make()
    for (_, key, i, j, bare), tape in w.episodes(panel, tag, batch):
        if not bare:
            rec = {}
            outcomes = []
        for arm, route in [(1, 0), (2, 1)] if bare else [(0, 0)]:
            z, y = score(tape, route, ctrl)
            z["id"] = [8 + batch + 2 * int(location != HERE), tag, key, i, j, arm]
            rec[ARMS[arm]] = z
            outcomes.append(y)
        if bare:
            rec["front"] = [v.diff(a, b) for a, b in zip(outcomes, outcomes[1:])]
            table.setdefault(key, []).append(rec)
    for k, rows in table.items():
        print(stamp, tag, k, digest(rows), flush=True)
    path = location / f"{tag}{batch}.json"
    if path.exists():
        assert read(path) == table
    else:
        path.write_bytes(
            (json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )


def job(pair):
    collect(panel, *pair, HERE, controllers, "FUTURE49")


def run():
    if sys.argv[1:] == ["seal"]:
        put(HERE / "seal.json", seal())
        return
    assert seal() == read(HERE / "seal.json")
    if len(sys.argv) > 1:
        job((sys.argv[1], int(sys.argv[2])))
    else:
        w.parallel(job, [(t, b) for t in panel.SIZES for b in range(2)])


if __name__ == "__main__":
    run()
