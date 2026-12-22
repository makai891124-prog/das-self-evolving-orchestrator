"""Audit the feasible five-purchase continuations and prices, outside deployment."""

from .council import *
from ..merge46.route import fields, sense, local
from ..scope46 import check as last
from .. import review46 as A, retest46 as B, panels46, reserve46
import gzip

# 0 = commit now, 1..2 = advance on either branch, 3..9 = screen a menu point.
NQ = 10
ARMS = ("main", "cut", "bare")


def start(tape, route):
    pay, n, law, f = early(tape, route)
    r = signs(pay, n)
    assert len(pay) == 49
    pts, miss = read_modes(tape, pay, n, law, f, r)
    x = fields(r, law, sense(pay, pts, miss)) if min(r) < 0 else []
    return pay, n, law, f, r, pts, x


def candidates(tape, pay, pts):
    used = {x for _, x in pay}
    menu = tape.menu(pay, len(pay) - len(tape.start))
    return [None, pts[0], pts[1]] + [x if x not in used else pts[0] for x in menu]


def move(tape, path, state, a):
    pay, n, law, f, r, pts, x = state
    t = len(path) - 49
    if t:
        pts = read_modes(tape, path, n, law, f, r)[0]
    return pts[int(bool(x) and ((a == 1 and t == 0) or (a == 2 and t == 3)))]


def response(pay, n, p):
    # Re-rank on the common augmented ledger. No predictions from other arms.
    r = signs(pay + (p,), n)
    u = r[-1]
    b = r[:-1]
    y, x = p
    d = [v.diff(y, z) for z, _ in pay]
    order = sorted(
        range(49), key=lambda i: sum((a - b) ** 2 for a, b in zip(x, pay[i][1]))
    )
    return [
        u,
        u - min(b),
        u - b[-1],
        sum(z < u for z in b),
        d.count(-1),
        d.count(0),
        d[order[0]],
        sum(d[i] for i in order[:5]),
        sum(d[n:]),
        sum(d[-2:]),
        sum(t != 0 for t in d[n:]),
        d[48],
    ]


def audit(tape, state):
    pay, n, law, f, r, pts, x = state
    qs = candidates(tape, pay, pts)
    tape.obj.reset()
    bank = {}

    def ask(z):
        if z not in bank:
            bank[z] = buy(tape, z)
        return bank[z]

    branches = []
    for a in range(3):
        path = pay
        for t in range(5):
            path += (ask(move(tape, path, state, a)),)
        branches.append(path[49:])
    ends = []
    info = []
    hits = []
    for q in qs:
        pref = () if q is None else (ask(q),)
        info.append(response(pay, n, pref[0]) if pref else [])
        # The evidence point is kept physically. A continuation sees it only if it
        # asks for it. Then the cached score restores one slot at zero new cost.
        for branch in branches:
            purchases = (pref + tuple(item for item in branch if item[1] != q))[:5]
            assert len(set(z for _, z in pay + purchases)) == 54
            ends.append(v.view(pay + purchases))
            hits.append(int(q in [z for _, z in branch]))
    v.query_meter(tape.row, len(bank))
    row = dict(
        r=list(r),
        x=x,
        obs=info,
        y=[v.diff(z, ends[0]) for z in ends],
        hits=hits,
        calls=len(bank),
        el=v.diff(ends[1], ends[2]),
        ranks=[sum(v.diff(t, z) == 1 for t in ends) for z in ends],
    )
    return row, ends


def collect(job):
    stage, tag, batch, folder = job
    pan, src = [(panels46, A.Q), (reserve46, B.Q)][stage]
    name = f"{stage}_{tag}{batch}"
    doc = read(src / f"{tag}{batch}.json")
    rows = []
    for (t, key, i, j, bare), tape in episodes(pan, tag, batch):
        for arm, route in [("cut", 0), ("bare", 1)] if bare else [("main", 0)]:
            rec = doc[key][i * 4 + j][arm]
            if not rec["root"]:
                continue
            state = start(tape, route)
            assert state[-1] == rec["root"]
            row, ends = audit(tape, state)
            assert row["r"] == rec["r"]
            assert row["y"][:3] == [
                A.value(int(rec["win"], 16), int(rec["loss"], 16), i)
                for i in (0, 256, 4)
            ]
            rows.append(dict(idx=[stage, t, key, i, j, arm], **row))
    with gzip.open(folder / (name + ".gz"), "wt", encoding="utf8") as writer:
        json.dump(rows, writer, separators=(",", ":"))
    item = dict(
        name=name, sha=digest(rows), n=len(rows), calls=sum(r["calls"] for r in rows)
    )
    print("LEDGER47", item, flush=True)
    return item


def assemble(folder, tag=None):
    folder.mkdir(parents=True, exist_ok=True)
    docs = parallel(
        collect,
        [
            (s, t, k, folder)
            for s in (0, 1)
            for t in A.TAGS
            if tag is None or t == tag
            for k in (0, 1)
        ],
    )
    if tag:
        assert len(docs) == 4 and all(d in read(HERE / "index.json") for d in docs)
    else:
        put(HERE / "index.json", docs)


def history(folder):
    rows = []
    for idx in read(HERE / "index.json"):
        with gzip.open(folder / (idx["name"] + ".gz"), "rt", encoding="utf8") as fp:
            a = json.load(fp)
        assert digest(a) == idx["sha"]
        rows += a
    return rows


if __name__ == "__main__":
    assemble(Path(sys.argv[1]), *sys.argv[2:])
