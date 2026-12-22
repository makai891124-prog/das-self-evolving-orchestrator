"""Prospective live prefix and policy first. All forks and bounds are retrospective."""

from .learn import *
from .. import panels45 as panel
from hashlib import sha256


@lru_cache(None)
def weights():
    return read(HERE / "weights.json")


def live(tape, bare):
    paid, n, law, fixed = early(tape, bare)
    model = weights()["history"][-1]["models"]["full"]
    r = signs(paid, n)
    seq = []
    for t in range(5):
        points, miss = read_modes(tape, paid, n, law, fixed, r)
        p = signs(paid, 49)
        x = features(r, law, p, observations(r, p, points, miss))
        m = decide(model[t], x) if min(r) < 0 else 0
        seq.append(m)
        paid += (buy(tape, points[m]),)
    v.query_meter(tape.row, 54 - len(tape.start))
    assert len(set(x for y, x in paid)) == len(paid) == 54
    return paid, n, law, seq


def masked(row, model, mode):
    j = 0
    seq = []
    prev = 0
    for t in range(5):
        x = row["columns"][0 if mode == "stale" else j]
        a = decide(model[t], x)
        if mode == "no_restore":
            a |= prev
        if mode == "rank_only":
            a &= 1
        if mode == "proposal_only":
            a &= 2
        j = row["nodes"][j][2][a]
        prev = a
        seq.append(a)
    return seq


def leaf(row, s):
    j = 0
    for a in s:
        j = row["nodes"][j][2][a]
    assert j < 0
    return -1 - j


def packed(outcomes, sign):
    return format(sum(1 << i for i, y in enumerate(outcomes) if y == sign), "x")


def probe(tape, bare):
    actual, n, law, seq = live(tape, bare)
    y = v.view(actual)
    path, n2, d, f = original(tape, bare)
    assert path[:49] == actual[:49] and n2 == n and law == d["plan"] % 4
    old = v.view(path)
    control = v.Rich(tape)
    other = dict(
        old=old,
        primary44=v.view(b.first.live(tape, bare)[0]),
        v44b=v.view(b.deploy(tape, bare)[0]),
        single=control.run(0, lambda z, _: v.base42(z))[0],
        rank=control.run(0, 0)[0],
        predict=control.run(3, 3)[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        restart=v.retry(tape.row, tape.start, tape.seed),
    )
    r = signs(path[:49], n)
    w = weights()
    hist = w["history"]
    models = hist[-1]["models"]
    schedules = dict(
        always_rank=[1] * 5,
        always_proposal=[2] * 5,
        always_both=[3] * 5,
        global_best=hist[-1]["schedule"],
        random=random.Random(tape.seed + 4517).choice(w["draws"]),
        closure=closure(seq),
    )
    alt = {
        **models,
        "attack": w["attack"],
        **{f"stage{i}": h["models"]["full"] for i, h in enumerate(hist)},
    }
    modes = ("stale", "no_restore", "rank_only", "proposal_only")
    if min(r) < 0:
        g, ends = develop(tape, path, n, law, f, True)
        g["columns"] = [features(r, law, p, dyn) for p, dyn, e in g["nodes"]]
        schedules.update({k: rollout(g, m)[0] for k, m in alt.items()})
        schedules.update({k: masked(g, models["full"], k) for k in modes})
        labels = expanded(g)
        ids = {k: leaf(g, s) for k, s in schedules.items()}
        calls = g["calls"]
    else:
        schedules = {k: [0] * 5 for k in [*schedules, *alt, *modes]}
        ids = dict.fromkeys(schedules, 0)
        calls = 0
        labels = [0] * 1024
        ends = [old]
    assert (
        schedules["full"] == seq
        and ends[ids["full"]] == y
        and (actual == path) == (ids["full"] == 0)
    )
    other.update({k: ends[j] for k, j in ids.items()})
    return y, dict(
        n=n,
        prefix=len(tape.start),
        r=list(r),
        law=law,
        calls=calls,
        paths=len(ends),
        win=packed(labels, 1),
        loss=packed(labels, -1),
        codes={k: code(s) for k, s in schedules.items()},
        leaf=ids,
        delta={k: v.diff(y, z) for k, z in other.items()},
        relative={k: v.diff(z, old) for k, z in other.items()},
    )


def seal():
    assert b.seal() == read(b.HERE / "seal.json")
    files = list(HERE.glob("*.py")) + [
        HERE / "plan.md",
        b.HERE / "seal.json",
        SRC / "panels45.py",
        SRC / "panels45.md",
        SRC / "retest44.json",
    ]
    files += [
        HERE / (s + ".json")
        for s in (
            "advice",
            "sources",
            "policies",
            "edited",
            "training",
            "meter",
            "limits",
            "weights",
        )
    ]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, batch):
    assert seal() == read(HERE / "seal.json")
    table = {}
    for (t, k, i, j, bare), tape in episodes(panel, tag, batch):
        y, result = probe(tape, bare)
        if not bare:
            main = result
            score = y
        else:
            table.setdefault(k, []).append(
                dict(i=i, j=j, main=main, bare=result, prefix_change=v.diff(score, y))
            )
    for key, rows in table.items():
        print("READ45", tag, key, digest(rows), flush=True)
    path = HERE / f"{tag}{batch}.json"
    if path.exists():
        assert read(path) == table
    else:
        path.write_bytes(
            (json.dumps(table, separators=(",", ":"), sort_keys=True) + "\n").encode()
        )


def execute(job):
    run(*job)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        parallel(execute, [(t, i) for t in panel.SIZES for i in range(2)])
    elif sys.argv[1] == "seal":
        put(HERE / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
