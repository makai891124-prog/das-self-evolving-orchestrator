"""Prospective trials. The solver cannot inspect a second branch or an oracle."""

from .audit import *
from ..continuations import blind as v33
from .. import frame_retest as rt
import networkx as nx

CITIES = {
    "ch130": "29bd5f835fd2139f54726e2e1e727c911f871453",
    "ch150": "b21eb0a9ce64061f19434a8672dc07df976f1072",
    "kroB150": "0a7735e93e3cb68b06a0fb155693a9d2d431497d",
    "pr144": "272a97d99deec12e11baa649c165718bf14473d7",
}
GRAPHS = {
    "ladder13": lambda: nx.ladder_graph(13),
    "wheel19": lambda: nx.wheel_graph(19),
    "clique9x11": lambda: nx.complete_bipartite_graph(9, 11),
    "cycle23": lambda: nx.cycle_graph(23),
}
ARCHIVE = "advice prior_a prior_b generations rounds mutations repairs coordinates exploration induced".split()
RIVALS = ("original", "near", "equal", "unconditional")


def seal34():
    if v33.seal() != read(v33.ROOT / "freeze.json"):
        raise ValueError("v33 drift")
    files = (
        list(HOME.glob("*.py"))
        + [HOME / (k + ".json") for k in ARCHIVE]
        + [
            v33.ROOT / "freeze.json",
            HOME.parent / "trace_study33.py",
            HOME.parent / "trace_replica33.py",
            HOME.parent / "bit_retest33.py",
            HOME.parent / "critical_a33.json",
            HOME.parent / "critical_b33.json",
        ]
    )
    return {
        p.relative_to(HOME.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def fresh(tag, batch, off, cache):
    if tag == "routes":
        with override.dict(rt.tasks32.FILES, CITIES, clear=True):
            families = list(rt.tasks32.load_tours(cache))
    elif tag == "cuts":
        families = [(k, None) for k in GRAPHS]
    else:
        families = [(i, None) for i in (rt.FIDS if tag == "bits" else range(1, 25))]
    for idx, (k, pts) in enumerate(families):
        for u in range(2 if tag in ("bits", "bbob") else 3):
            seed = (
                20180000
                + 2000000 * batch
                + 100000 * TAGS.index(tag)
                + idx * 200
                + u * 20
            )

            def task(c, t):
                if tag == "routes":
                    obj = rt.Tour(pts, seed + c)
                if tag == "cuts":
                    with override.object(nx, k, GRAPHS[k], create=True):
                        obj = rt.Cut(k, seed + c)
                if tag == "bits":
                    obj = rt.Bits(k, [81, 121][u], 311 + 10 * batch + 2 * u + c)
                if tag == "bbob":
                    obj = rt.Black(k, [5, 12][u], 351 + 10 * batch + 2 * u + c)
                d = obj.d if tag != "bbob" else [5, 12][u]
                return tag, str(k), off, obj, choices(d, seed + t, off), bool(t % 2)

            yield str(k), u, task(0, 0), [
                [task(c, t + 1) for t in range(4)] for c in [0, 1]
            ], [[task(c, t + 11) for t in range(4)] for c in [0, 1]]


def compare(f, r, e, prior, old_raw, fn):
    a = plan(prefix(r, prior))["v31"]
    ref = roll(f, r, prior, ["", a, a])["loss"]
    if play31(f, r, prior, a) != ref:
        raise ValueError("frozen reference changed")
    y = play31(f, r, prior, a, fn)
    s = old_strategy()
    v = old.incumbent(old.visible(old.screen(r), old_raw))
    w = old.pick(s, old.observe(old.visible(old.screen(r), old_raw)), v)
    base = {
        "v31": ref,
        "v33": old.replay(f, r, old_raw, w),
        "v32": play(f, r, old_raw, 0, True)[2],
    }
    fixed = {k: solve(k, r[3], r[5], r[2], r[4])[0] for k in RIVALS}
    extra = {k: solve(k, e[3], e[5], e[2], e[4])[0] for k in RIVALS}
    return dict(
        original_action=a,
        delta={k: diff(y, x) for k, x in {**base, **fixed}.items()},
        restart={k: diff(y, min(x, extra[k])) for k, x in fixed.items()},
    )


@lru_cache(None)
def old_strategy():
    return read(v33.ROOT / "learning.json")["policy"]["selected"]["rule"]


def summarize(rows):
    point = {k: old.count(r["delta"][k] for r in rows) for k in rows[0]["delta"]}
    paid = {}
    for h in [1, 2, 4]:
        for phase in range(h):
            if h * sum(r["t"] % h == phase for r in rows) != len(rows):
                raise ValueError("cost")
            paid[f"{h}_{phase}"] = {
                k: old.count(
                    r["restart" if r["t"] % h == phase else "delta"][k] for r in rows
                )
                for k in RIVALS
            }
    return dict(n=len(rows), point=point, paid=paid)


def panel(tag, cache, times=None):
    if tag not in TAGS or read(HOME / "freeze.json") != seal34():
        raise ValueError("wrong seal")
    f = policies()[0]
    study = read(HOME / "induced.json")
    fn = programs()[study["policy"]["selected"]]
    panels = {}
    wall = {}
    for batch, off in product([0, 1], [False, True]):
        name = str(batch) + ("_random" if off else "_halton")
        rows = []
        by_rule = defaultdict(Counter)
        timing = Counter()
        historical = []
        for family, u, h, series, extra in fresh(tag, batch, off, cache):
            prior = play(f, h, None, 0, False)[0]
            raw = play(f, h, None, 0, True)[0]
            historical.extend(stress(f, raw, series[0], series[1][1]))
            for c, g in enumerate(series):
                branches = challenged(f, g[0], raw, study, timing if times else None)
                for k, q in branches.items():
                    by_rule[k].update(q)
                for t, r in enumerate(g):
                    z = compare(f, r, extra[c][t], prior, raw, fn)
                    z.update(t=t, c=c, family=family, u=u)
                    rows.append(z)
        tests = compressed(historical)
        historic = {
            key: verdict(tests, study[key]["selected"]) for key in ("initial", "frozen")
        }
        groups = [summarize([z for z in rows if z["c"] == c]) for c in range(2)]
        panels[name] = dict(
            all=summarize(rows),
            stable=groups[0],
            changed=groups[1],
            verify=by_rule,
            prior_stress=historic,
            records=rows,
        )
        wall[name] = timing
        print(
            tag,
            name,
            panels[name]["all"]["point"]["v31"],
            historic["frozen"]["stats"],
            flush=True,
        )
    put(HOME / (tag + ".json"), panels)
    if times:
        put(times / (tag + "-times.json"), wall)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HOME / "freeze.json", seal34())
    else:
        panel(
            sys.argv[1],
            Path(sys.argv[2]),
            Path(sys.argv[3]) if len(sys.argv) > 3 else None,
        )
