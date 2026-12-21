"""Prospective challenge to an empirical trace compression, after the main study.

The memory score is the only edited field. Each context is evaluated from the
same prior. Freeze two batches. Refit only after the first, and only if an
actual payoff change escaped detection. Never feed these results to the solver.
"""

from .trace_study33 import *
from .continuations import blind as experiment

INPUTS = {
    "eil101": "9672f849e2b50f8f78731d0bc19c85c8080bbe4d",
    "pr124": "37dd6ce4735e6a99134bf6d2bf7c08da4b355d5b",
    "pr136": "34e4b8440d2f0d13052d255c8ed834df7211d9f5",
    "kroA150": "7cb1012056e947f817d428ada71596b767d43323",
}
NETS = ("house_graph", "house_x_graph", "diamond_graph", "bull_graph")


def population(cache, j):
    bits, black = rt.Bits, rt.Black

    def binary(k, n, i):
        return bits(k, dimension(k, n), i + 60 + 10 * j)

    def continuous(k, n, i):
        return black(k, n, i + 60 + 10 * j)

    def seed(d, s, off):
        return choices(d, s + 8000000 + 1000000 * j, off)

    def tour(x, s):
        return original_tour(x, s + 8000000 + 1000000 * j)

    def cut(x, s):
        return original_cut(x, s + 8000000 + 1000000 * j)

    original_cut, original_tour = rt.Cut, rt.Tour
    with override.multiple(
        rt, Bits=binary, Black=continuous, Tour=tour, Cut=cut
    ), override.multiple(experiment, CITIES=INPUTS, GRAPHS=NETS, choices=seed):
        return [
            z
            for tag in TAGS
            for off in (False, True)
            for z in sample33(cache, tag, False, off)
        ]


def report(data, rule):
    r = audit33(data, rule)
    for tag in ["all", *TAGS, "hidden", "visible"]:
        group = [
            z
            for z in data
            if tag == "all"
            or z["tag"] == tag
            or (tag == "hidden" and z["hidden"])
            or (tag == "visible" and not z["hidden"])
        ]
        mini = r["counts"][tag]
        for name, slots in [("prefix", [14]), ("suffix", range(14, 18))]:
            passed = [z for z in group if z["flags"].isdisjoint(slots)]
            mini[name + "_skip"] = len(passed)
            mini[name + "_miss"] = sum(z["effect"] for z in passed)
        if mini["suffix_miss"]:
            raise ValueError("writer contract invalid")
    r["counterexample"] = next(
        (
            dict(z, flags=sorted(z["flags"]))
            for z in data
            if z["effect"] and z["flags"].isdisjoint(rule)
        ),
        None,
    )
    return r


def validate(cache):
    if seal() != read(ROOT / "freeze.json"):
        raise ValueError("drift")
    old = read(ROOT.parent / "traces33_dev.json")["selected"]
    first = population(cache, 0)
    a = report(first, old)
    new = old
    if a["counts"]["all"]["miss"]:
        previous = [z for tag in TAGS for z in sample33(cache, tag, True, False)]
        new = fit(previous + first)
    print(old, a["counts"]["all"], "next", new, flush=True)
    put(ROOT.parent / "trace_a33.json", dict(rule=old, first=a, next_rule=new))
    second = population(cache, 1)
    b = report(second, old)
    c = report(second, new)
    print(new, c["counts"]["all"], flush=True)
    put(ROOT.parent / "trace_b33.json", dict(fixed=b, adapted=c, rule=new))


if __name__ == "__main__":
    validate(Path(sys.argv[1]))
