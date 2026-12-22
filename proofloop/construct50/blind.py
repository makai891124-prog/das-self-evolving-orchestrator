"""Purchase once. Only then may the isolated audit query counterfactual endpoints."""

from .learn import *
from .. import panels50 as panel
from ..reopen49 import blind as last
from hashlib import sha256


def hashes(files):
    return {
        p.relative_to(b.SRC).as_posix(): sha256(
            p.read_bytes().replace(b"\r\n", b"\n")
        ).hexdigest()
        for p in sorted(files)
    }


def seal():
    assert last.seal() == read(last.ROOT / "seal.json")
    fixed = "assets advice sources programs retry filters index models".split()
    return hashes(
        list(HERE.glob("*.py"))
        + [HERE / (k + ".json") for k in fixed]
        + [
            HERE / "plan.md",
            b.SRC / "panels50.py",
            b.SRC / "panels50.md",
            last.ROOT / "seal.json",
        ]
    )


def alternatives(pay, mid, pts, x, old, gene):
    a, u = matrix(pay[:-1], old)
    z, vv = matrix(pay, old)
    blocked = {p for _, p in pay}

    def new(best, table):
        return propose((best, table), gene, blocked, old)

    pre = new(a, u)
    post = new(z, vv)
    signals = geometry(pay, mid, pts, x, old, pre, post)
    candidates = menu(pts, x, old, pre, post)
    # Position 5 updates the anchor only, 6 the coordinate priorities only.
    # 7 shifts the assignment of the same priorities to challenge specificity.
    candidates.extend([new(z, u), new(a, vv), new(z, np.roll(vv, 1, axis=1))])
    return signals, candidates


def choose(model, signals, points):
    return {k: act(tree, signals) for k, tree in model["trees"].items()}


def runone(tape, route, model, select):
    pay, mid, pts, x, old = prefix(tape, route)
    signal, choices = alternatives(pay, mid, pts, x, old, model["gene"])
    picks = select(model, signal, choices)
    selected = picks["router"]
    end = pay + (b.w.buy(tape, choices[selected]),)
    assert len(set(p for q, p in end)) == len(end) == 54
    v.query_meter(tape.row, 54 - len(tape.start))
    actual = v.view(end)
    # All independent rival calls have their own physical meter.
    refs = b.references(tape, route)
    offers = choices + list(pts)
    values, calls = judge(tape, pay, offers)
    assert values[selected] == actual
    return dict(
        x=signal,
        a=alias(offers),
        y=b.codes(values + refs),
        pick=picks,
        calls=calls,
        old=old is not None,
        novel=choices[3] not in pts,
        changed=choices[3] != choices[2],
        improved=pay[-1][0] + 1e-9 < v.view(pay[:-1]),
        start=len(tape.start),
    ), actual


def collect(task, home, pair, stamp, select):
    tag, batch = pair
    model = read(home / "models.json")[-1]
    table = {}
    for (_, key, i, j, bare), tape in b.w.episodes(task, tag, batch):
        if not bare:
            rec = {}
            outcomes = []
        for arm, route in [(1, 0), (2, 1)] if bare else [(0, 0)]:
            z, y = runone(tape, route, model, select)
            z["id"] = [batch, tag, key, i, j, arm]
            rec[b.ARMS[arm]] = z
            outcomes.append(y)
        if bare:
            rec["front"] = [v.diff(a, u) for a, u in zip(outcomes, outcomes[1:])]
            table.setdefault(key, []).append(rec)
    for k, rows in table.items():
        print(stamp, tag, k, digest(rows), flush=True)
    path = home / f"{tag}{batch}.json"
    if path.exists():
        assert read(path) == table
    else:
        path.write_bytes(
            (json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )


def job(pair):
    collect(panel, HERE, pair, "CONSTRUCT50", choose)


def launch(task, home, check, worker):
    if sys.argv[1:] == ["seal"]:
        put(home / "seal.json", check())
        return
    assert check() == read(home / "seal.json")
    if len(sys.argv) > 1:
        worker((sys.argv[1], int(sys.argv[2])))
    else:
        b.w.parallel(worker, [(t, i) for t in task.SIZES for i in range(2)])


if __name__ == "__main__":
    launch(panel, HERE, seal, job)
