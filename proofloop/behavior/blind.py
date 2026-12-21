"""Prospective paired evaluation. The solver has no access to the witness generator."""

from .audit import *
import networkx as nx

CITIES = {
    "pr152": "9ebda45a3063c5f1b1f34580b61cb7469747c1da",
    "pr226": "d25bcd43f4fa1fa0ac64dd570e00c1dc0a0a59b2",
    "kroA200": "2c0aa52107a19279aad9cfcd7f0282108326bd01",
    "kroB200": "73b23c1890d1c1ee7fff38c88978298a40b730a2",
}
GRAPHS = {
    "ring9": lambda: nx.circular_ladder_graph(9),
    "two7": lambda: nx.barbell_graph(7, 4),
    "path9": lambda: nx.lollipop_graph(9, 9),
    "board45": lambda: nx.grid_2d_graph(4, 5),
}
DATA = "advice programs cycles keys trials revisions feedback choice prior_bits prior_routes prior_bbob prior_cuts".split()


def seal35():
    if v34.seal34() != read(v34.HOME / "freeze.json"):
        raise ValueError("ancestor")
    files = (
        list(ROOT.glob("*.py"))
        + [ROOT / (t + ".json") for t in DATA]
        + [v34.HOME / "freeze.json", ROOT / "protocol.md"]
    )
    return {
        p.relative_to(ROOT.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def new(tag, batch, off, cache):
    ctor = v34.rt.Bits

    def resized(k, n, i):
        return ctor(k, {81: 49, 121: 100}[n], i)

    with override.multiple(v34, GRAPHS=GRAPHS, CITIES=CITIES), override.object(
        v34.rt, "Bits", resized
    ):
        yield from v34.fresh(tag, batch, off, cache)


def compare(f, r, e, p, raw, selected):
    a = v34.plan(v34.prefix(r, p))["v31"]
    base = v34.roll(f, r, p, ["", a, a])["loss"]
    if v34.play31(f, r, p, a) != base:
        raise ValueError("baseline")
    result = apply(f, r, p, a, selected)
    s = v34.old_strategy()
    o = v34.old
    v = o.incumbent(o.visible(o.screen(r), raw))
    w = o.pick(s, o.observe(o.visible(o.screen(r), raw)), v)
    frozen = dict(
        v31=base,
        v32=play(f, r, raw, 0, True)[2],
        v33=o.replay(f, r, raw, w),
        v34=apply(f, r, p, a, "mutate0"),
    )
    fixed = {k: v34.solve(k, r[3], r[5], r[2], r[4])[0] for k in v34.RIVALS}
    extra = {k: v34.solve(k, e[3], e[5], e[2], e[4])[0] for k in v34.RIVALS}
    return dict(
        action=a,
        delta={k: diff(result, y) for k, y in {**frozen, **fixed}.items()},
        restart={k: diff(result, min(y, extra[k])) for k, y in fixed.items()},
    )


def panel(tag, cache, times=None):
    if tag not in TAGS or read(ROOT / "freeze.json") != seal35():
        raise ValueError("freeze drift")
    study = read(ROOT / "choice.json")
    f = policies()[0]
    rec = {}
    clocks = {}
    for batch, off in product([4, 5], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        rows = []
        clock = Counter()
        for family, u, h, series, extra in new(tag, batch, off, cache):
            p = play(f, h, None, 0, False)[0]
            raw = play(f, h, None, 0, True)[0]
            for c, g in enumerate(series):
                for t, r in enumerate(g):
                    row = compare(f, r, extra[c][t], p, raw, study["solver"])
                    row.update(t=t, c=c, family=family, u=u)
                    rows.append(row)
        chosen = study["by_domain"][tag]["selected"]
        trials = examine(
            stream(tag, cache, batch, off, chosen, new), study, clock if times else None
        )
        clocks[key] = clock
        rec[key] = dict(
            all=v34.summarize(rows),
            stable=v34.summarize([z for z in rows if not z["c"]]),
            changed=v34.summarize([z for z in rows if z["c"]]),
            checks=trials,
            records=rows,
        )
        print(
            tag,
            key,
            rec[key]["all"]["point"]["v31"],
            trials["stats"]["short_wrong"],
            trials["stats"]["revoked"],
            flush=True,
        )
    put(ROOT / (tag + ".json"), rec)
    if times:
        put(times / (tag + "-times.json"), clocks)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT / "freeze.json", seal35())
    else:
        panel(
            sys.argv[1],
            Path(sys.argv[2]),
            Path(sys.argv[3]) if len(sys.argv) > 3 else None,
        )
