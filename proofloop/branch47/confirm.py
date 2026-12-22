"""Confirm on disjoint targets. Score the rejected route even if the guard abstains."""

from .grow import *
from .. import reserve47 as panel


@lru_cache(None)
def policies():
    trace = read(ROOT / "models.json")
    return dict(
        guard=trace[-1]["model"],
        **trace[-1]["models"],
        **{f"step{k}": p["model"] for k, p in enumerate(trace)},
    )


def outcomes(sig):
    menu = policies()
    picks = {k: decide(p, sig) for k, p in menu.items()}
    picks.update(old=0, early=1, late=2)
    # A gate which chooses the full reader or the late reader can only
    # consume already shared queries. Remove each feedback slot separately.
    for j in range(3):
        alt = {k: list(x) for k, x in sig.items()}
        if "2" in alt:
            offset = 279 + 14 * j
            alt["2"][offset : offset + 14] = [0] * 14
        picks["mask" + str(j)] = decide(menu["built"], alt)
    return picks


def probe(tape, route):
    state = start(tape, route)
    path, log, pick = walk(tape, state, policies()["guard"])
    score = v.view(path)
    # Run the rejected policy in a fresh physical ledger before seeing other paths.
    other = start(tape, route)
    assert state[:3] == other[:3] and state[-1] == other[-1]
    shadow, trace, s = walk(tape, other, policies()["built"])
    y = v.view(shadow)
    sig = {str(z["alt"]): z["features"] for z in log}
    assert pick == 0
    assert all(z["features"] == sig[str(z["alt"])] for z in trace)
    picks = outcomes(sig)
    assert s == picks["built"] and pick == picks["guard"]
    pay, n, law, f, r, pts, x = state
    if x:
        row, ends = audit(tape, state)
        v47 = first.decisions(row)
        calls = row["calls"]
        assert all(str(i) in sig or ends[i] == ends[0] for i in (1, 2))
        assert not any(len(z["features"]) != 279 + 14 * z["t"] for z in log)
        for k in ("real", "v46b", "timing", "withdraw", "blind"):
            picks["v47_" + k] = v47[k]
    else:
        ends = [y] * 30
        calls = 0
        picks.update(
            {"v47_" + k: 0 for k in ("real", "v46b", "timing", "withdraw", "blind")}
        )
    assert score == ends[0] and y == ends[s]
    controls = v.Rich(tape)
    out = dict(
        single=controls.run(0, lambda z, _: v.base42(z))[0],
        rank=controls.run(0, 0)[0],
        predict=controls.run(3, 3)[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        retry=v.retry(tape.row, tape.start, tape.seed),
    )
    out.update({k: ends[i] for k, i in picks.items()})
    return y, dict(
        sig=sig,
        eligible=bool(x),
        calls=calls,
        prefix=len(tape.start),
        id=picks,
        win=first.encode(ends),
        real_cost=len(path),
        shadow_cost=len(shadow),
        delta={k: v.diff(y, z) for k, z in out.items()},
        guard={k: v.diff(score, z) for k, z in out.items()},
        timing=v.diff(ends[1], ends[2]),
    )


def seal():
    assert first.seal() == read(HERE / "seal.json")
    assert review47.run() == read(SRC / "review47.json")
    files = list(ROOT.glob("*.py")) + [
        ROOT / k for k in ("models.json", "index.json", "plan.md")
    ]
    files += [
        SRC / k
        for k in (
            "review47.json",
            "review47.py",
            "exchange47.py",
            "reserve47.py",
            "reserve47.md",
        )
    ] + [HERE / "seal.json"]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, batch):
    assert seal() == read(ROOT / "seal.json")
    table = {}
    for (t, key, i, j, bare), tape in episodes(panel, tag, batch):
        if not bare:
            full, x = probe(tape, 0)
        else:
            cut, y = probe(tape, 0)
            legacy, z = probe(tape, 1)
            table.setdefault(key, []).append(
                dict(
                    i=i,
                    j=j,
                    main=x,
                    cut=y,
                    bare=z,
                    front=v.diff(full, cut),
                    router=v.diff(cut, legacy),
                )
            )
    for k, z in table.items():
        print("LATE47", tag, k, digest(z), flush=True)
    p = ROOT / f"{tag}{batch}.json"
    if p.exists():
        assert read(p) == table
    else:
        p.write_bytes(
            (json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )


def execute_job(job):
    run(*job)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        parallel(execute_job, [(t, i) for t in panel.SIZES for i in range(2)])
    elif sys.argv[1] == "seal":
        put(ROOT / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
