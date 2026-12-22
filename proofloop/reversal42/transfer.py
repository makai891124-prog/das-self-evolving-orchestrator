"""Context-specific trust from already completed development interventions, prior to the next panel."""

from .calibrate import *
from ..resolve42 import blind as previous
from .. import follow42 as tasks


def decisions():
    reports = read(REV / "thresholds.json")
    output = []
    for upto in range(1, 6):
        both = []
        for p in range(2):
            candidates = []
            for family in reports:
                for j, entry in enumerate(reports[family][0]):
                    net = [
                        sum(r[j]["groups"][f"{m}_{p}"] for r in reports[family][:upto])
                        for m in (0, 1)
                    ]
                    candidates.append(
                        dict(model=family, limits=entry["limits"], net=net)
                    )
            # Count a full abstention as a tie, including in the worst observed orientation.
            best = max(
                candidates,
                key=lambda r: (min(r["net"]), sum(r["net"]), sum(r["limits"])),
            )
            both.append(best)
        output.append(both)
    return output


def train(folder):
    rows = read(folder / "contexts.json")
    assert digest(rows) == read(REV / "meter.json")["sha"]
    put(
        REV / "trust.json",
        dict(
            schedule=decisions(),
            trees={s: fit(rows, 6, s == "full") for s in ["full", "old"]},
        ),
    )


@lru_cache(None)
def bank():
    schedule = read(REV / "trust.json")
    earlier = read(REV / "policies.json")

    def pick(i, p):
        cfg = schedule["schedule"][i][p]
        key = cfg["model"]
        trees = earlier[key][i]["trees"] if i < 4 else schedule["trees"][key]
        return dict(trees=trees, limits=cfg["limits"])

    return [[pick(i, p) for i in range(5)] for p in range(2)]


@lru_cache(None)
def common():
    return read(REV / "policies.json")["full"][-1]


def audit(ar, bare, verify):
    def apply(cfg):
        def act(f, prior):
            return verdict(cfg, f, prior)

        return ar.run(act, act, True)

    y, states, laws, moves, effects = apply(bank()[bare][-1])
    p, q = laws
    # Continue the same first half without changing its law.
    stay = ar.run(p, p)[0]
    singles = ar.run(0, lambda f, prior: base42(f))[0]
    rank = ar.run(0, 0)[0]

    def old(f, prior):
        node = previous.heads()["full"][0 if not prior else 1 + prior[0]]
        return descend(node, expanded(f[: len(FIELD)]))

    earlier = ar.run(old, old)[0]
    vals = {
        "rank": rank,
        "single": singles,
        "stay": stay,
        "primary": earlier,
        "pooled": apply(common())[0],
    }
    if verify:
        assert rank == previous.rank_only(ar.t)
        ctrl = Arena(ar.t)
        assert singles == previous.choose(ctrl, previous.heads()["single"])[0]
        assert earlier == previous.choose(ctrl, previous.heads()["full"])[0]
    if not bare:
        for i, name in enumerate(LAWS[1:], 1):
            vals[name] = ar.run(i, i)[0]
        vals["mid_only"] = ar.run(0, lambda f, prior: verdict(bank()[0][-1], f, prior))[
            0
        ]
        vals["early_only"] = ar.run(p, lambda f, prior: base42(f))[0]
        vals["local"] = view(extend(ar.t.row, ar.t.start, "near", ar.t.seed)[0])
        vals["retry"] = retry(ar.t.row, ar.t.start, ar.t.seed)
        vals["simple"] = view(ar.t.paid(ar.t.default)[0])
    snapshots = [apply(c)[0] for c in bank()[bare][:-1]] + [y]
    other = [ar.run(p, i)[0] for i in range(4)]
    assert other[q] == y and other[p] == stay
    return y, dict(
        laws=laws,
        moves=moves,
        effects=effects,
        prefix=ar.size,
        mid=states[1][16],
        delta={k: diff(y, x) for k, x in vals.items()},
        stages={k: [diff(z, vals[k]) for z in snapshots] for k in ("rank", "single")},
        primary_single=diff(earlier, singles),
        primary_rank=diff(earlier, rank),
        options=[diff(u, stay) for u in other],
    )


def seal():
    assert previous.seal() == read(HOME / "seal.json")
    files = (
        list(REV.glob("*.py"))
        + [
            REV / "plan.md",
            HOME / "seal.json",
            SRC / "review42.json",
            SRC / "follow42.py",
            SRC / "follow42.md",
        ]
        + [REV / f"{s}.json" for s in ("meter", "policies", "thresholds", "trust")]
    )
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, b):
    assert seal() == read(REV / "seal.json")
    f = policies()[0]
    table = {}
    for off in (False, True):
        for flip in [False] if tag == "bbob" else [False, True]:
            rows = []
            for i, task, s in tasks.fresh(tag, b, off, flip):
                prior = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    pair = []
                    for bare, model in enumerate((fixed(), BASELINE)):
                        start = base(f, prior, trip, model)[1]
                        query_meter(trip[0], len(start))
                        ar = Rich(Tape(trip[0], start, s + 800 + j))
                        pair.append(audit(ar, bare, j == 0))
                    rows.append(
                        dict(
                            i=i,
                            j=j,
                            main=pair[0][1],
                            bare=pair[1][1],
                            prefix_change=diff(pair[0][0], pair[1][0]),
                        )
                    )
            key = f"{b}_{int(off)}_{int(flip)}"
            table[key] = rows
            print("TRANSFER42", tag, key, digest(rows), flush=True)
    put(REV / f"{tag}{b}.json", table)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with ProcessPoolExecutor(max_workers=10) as pool:
            jobs = [pool.submit(run, t, b) for t in tasks.SIZES for b in range(2)]
            for j in jobs:
                j.result()
    elif sys.argv[1] == "seal":
        put(REV / "seal.json", seal())
    elif sys.argv[1] == "train":
        train(Path(sys.argv[2]))
    else:
        run(sys.argv[1], int(sys.argv[2]))
