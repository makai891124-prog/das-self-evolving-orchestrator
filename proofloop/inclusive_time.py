"""Time from both live snapshots, rebuilding first proposals separately for each method."""

from .speed35 import *


class Demand:
    def __init__(self, s, pos):
        self.s = s
        self.pos = pos
        self.created = 0

    def __getitem__(self, k):
        self.created += 1
        return perturb(k, self.s.proposal, 3 - self.pos)


def measure(tag, cache, output, lazy=False):
    study = read(ROOT / "choice.json")
    names = study["menu"]["order"]
    chosen = study["by_domain"][tag]["selected"]
    f = policies()[0]
    result = {}
    for batch, off in product([6, 7], [False, True]):
        timing = Counter()
        for name, u, h, groups, _ in new(tag, batch, off, cache):
            p = play(f, h, None, 0, True)[0]
            proj = table(chosen, adapter(h[3]))
            for j, k, r, a, b, _ in boundaries(f, p, groups[0], groups[1][1]):
                if not (state := next(cases(a, b), None)):
                    continue
                pos, x, y = state
                bills = {}
                expected = None
                for i in [(timing["n"] + s) % 3 for s in range(3)]:
                    t0 = perf_counter_ns()
                    qs = [
                        Demand(s, pos) if lazy else proposals(s, pos, list(actions()))
                        for s in (x, y)
                    ]
                    w = dict(qs=qs, r=r, pos=pos, x=x, y=y, f=f)
                    t = perf_counter_ns()
                    a1, n, steps = run_cached(
                        w, names, i == 2 and proj is not None, i != 0
                    )
                    end = perf_counter_ns()
                    if expected is None:
                        expected = a1
                    assert expected == a1
                    label = ["direct", "raw", "generated"][i]
                    timing[label] += end - t0
                    if not lazy:
                        timing[label + "_setup"] += t - t0
                    else:
                        timing[label + "_proposals"] += sum(s.created for s in qs)
                        bills[label] = (n, steps)
                if lazy:
                    for label, (calls, steps) in bills.items():
                        timing[label + "_calls"] += calls
                        timing[label + "_steps"] += steps
                timing["n"] += 1
        k = str(batch) + ("_random" if off else "_halton")
        assert timing["n"] == read(ROOT / ("speed_" + tag + ".json"))[k]["direct"]["n"]
        if lazy:
            for label, ref in [
                ("direct", "direct"),
                ("raw", "raw_suffix"),
                ("generated", "generated"),
            ]:
                for item in ("calls", "steps"):
                    assert (
                        timing[label + "_" + item]
                        == read(ROOT / ("speed_" + tag + ".json"))[k][ref][item]
                    )
        result[k] = timing
        print(k, timing["n"], flush=True)
    put(output, result)


if __name__ == "__main__":
    measure(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), len(sys.argv) > 4)
