"""Frozen paired protocol. Only prefixes and actions on the active path reach the learner."""

from .learn import *
from ..panels42 import fresh42, SIZES42


@lru_cache(None)
def heads():
    v = read(HOME / "controllers.json")
    z = read(HOME / "withdraw.json")
    return {
        **{s: l[-1] for s, l in v.items() if s != "source_no_model"},
        "single": z["single"],
        "restricted": z["restricted"],
        **{"stage" + str(i): h for i, h in enumerate(v["full"], 1)},
    }


def choose(arena, h, wrong=-1):
    def act(f, laws):
        k = 0 if not laws else 1 + laws[0]
        return descend(h[k], expanded(f), wrong if laws else -1)

    return arena.run(act, act, True)


def rank_only(tape):
    # Original baseline executed independently for a sample of each input group.
    def pick(a, t, opts):
        good = choices41(tape, a, t, opts)
        if not good:
            return tape.default
        X = sense(a, opts, good, t)
        return good[min(range(len(X)), key=lambda i: X[i][3])]

    return view(tape.paid(pick)[0])


def audit(r, a, seed, verify):
    tape = Tape(r, a, seed)
    ar = Arena(tape)
    h = heads()["full"]
    current, states, laws, moves, effects = choose(ar, h)
    p, q = laws
    values = {}
    for j, s in enumerate(LAWS):
        values[s] = ar.run(j, j)[0]
    if verify:
        assert values["rank"] == rank_only(tape)
        assert view(Controller(tape).solve("selected")[0]) == values["stable"]
        assert view(Controller(tape).solve("commit")[0]) == values["commit"]
    # Continue the exact same first half with every second-half rule, in separate replays.
    ends = []
    for j in range(4):
        u, trace, _, log, _ = ar.run(p, j, True)
        assert trace == states and log[: ar.half] == moves[: ar.half]
        ends.append(u)
    assert ends[q] == current and ends[p] == values[LAWS[p]]
    values["stay"] = ends[p]
    values["oracle"] = min(ends)
    values["inverted"] = choose(ar, h, 16)[0]
    # Commit to the first generator when its point is new. Substitute rank only for repeats.
    original = moves[0]

    def insist(hist, t, opts):
        return original if opts[original] is not None else ar.action(0, hist, t, opts)

    values["insist"] = view(tape.paid(insist)[0])
    for key, g in heads().items():
        if key == "full":
            continue
        y, _, l, _, _ = choose(ar, g)
        if key == "restricted":
            assert 3 not in l
        values[key] = y
    values["simple"] = view(tape.paid(tape.default)[0])
    values["local"] = view(extend(r, a, "near", seed)[0])
    values["retry"] = retry(r, a, seed)
    values["random"] = view(extend(r, a, "random", seed)[0])
    assert values["stage4"] == current
    row = dict(
        prefix=len(a),
        laws=laws,
        moves=moves,
        effects=effects,
        mid=states[1][16],
        delta={k: diff(current, x) for k, x in values.items()},
        final=[diff(y, ends[p]) for y in ends],
        relative={k: diff(v, values["rank"]) for k, v in values.items()},
        local={
            k: diff(values[k], values["local"])
            for k in ("commit", "stable", "stay", "predict", "rank")
        },
    )
    return current, row, values["rank"]


def assess(f, p, trip, seed, verify):
    r = trip[0]
    a = base(f, p, trip, fixed())[1]
    query_meter(r, len(a))
    y, row, primary_rank = audit(r, a, seed, verify)
    b = base(f, p, trip, BASELINE)[1]
    query_meter(r, len(b))
    ar = Arena(Tape(r, b, seed))
    z = choose(ar, heads()["full"])[0]
    rank = ar.run(0, 0)[0]
    one = choose(ar, heads()["single"])[0]
    return dict(
        row,
        bare_prefix=len(b),
        withdraw=diff(z, rank),
        withdraw_single=diff(z, one),
        prefix_change=diff(y, z),
        rank_change=diff(primary_rank, rank),
    )


def seal():
    assert seal41() == read(HOME41 / "seal.json")
    source = list(HOME.glob("*.py")) + [
        HOME / "plan.md",
        SRC / "panels42.py",
        SRC / "panels42.md",
        SRC / "challenge41.py",
        SRC / "challenge41.json",
        SRC / "review41.py",
        SRC / "review41.json",
        HOME41 / "seal.json",
        HOME41 / "remote.json",
    ]
    source.extend(
        HOME / (s + ".json")
        for s in [
            "source",
            "withdraw",
            "proposals",
            "features",
            "advice",
            "controllers",
            "revisions",
            "memory",
        ]
    )
    source.extend(HOME41 / (tag + str(b) + ".json") for tag in SIZES41 for b in (0, 1))
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(source)
    }


def run(tag, b):
    assert seal() == read(HOME / "seal.json")
    f = policies()[0]
    output = {}
    for off in (False, True):
        for flip in [False] if tag == "bbob" else [False, True]:
            k = f"{b}_{int(off)}_{int(flip)}"
            rows = []
            for i, task, s in fresh42(tag, b, off, flip):
                p = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    row = assess(f, p, trip, s + 800 + j, j == 0)
                    rows.append(dict(i=i, j=j, **row))
            print("ADAPT42", tag, k, digest(rows), flush=True)
            output[k] = rows
    put(HOME / f"{tag}{b}.json", output)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with ProcessPoolExecutor(max_workers=10) as pool:
            jobs = [pool.submit(run, tag, b) for tag in SIZES42 for b in range(2)]
            for job in jobs:
                job.result()
    elif sys.argv[1] == "seal":
        put(HOME / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
