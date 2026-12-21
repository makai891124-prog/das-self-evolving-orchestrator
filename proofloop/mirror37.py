"""Secondary coding reversal with physically matched initial observations on untouched instances."""

from .initiative37 import *
from .summit import program


class Mirror:
    def __init__(self, obj, reverse):
        self.obj = obj
        self.reverse = reverse

    def buy(self, q):
        if not self.reverse:
            return self.obj.buy(q)
        y, z = self.obj.buy([-5 if t >= 0 else 5 for t in q])
        return y, [-v for v in z]

    def __getattr__(self, k):
        return getattr(self.obj, k)


def test(tag, off):
    assert read(TRACE)[tag]["winner"] == (["abs", 0] if tag == "bits" else ["base", 0])
    model = read(ROOT37 / "weights.json")["snapshots"][-1]
    f = policies()[0]
    rt = v34.rt
    results = []
    for i in range(25 if tag == "bits" else 4):
        if tag == "bits":
            obj = rt.Bits(i + 1, 225, 4527)
        else:
            graphs = [
                lambda: nx.grid_2d_graph(15, 15),
                lambda: nx.complete_multipartite_graph(25, 60, 140),
                lambda: nx.cycle_graph(225),
                lambda: nx.random_regular_graph(4, 225, seed=3755),
            ]
            with override.object(nx, "new225", graphs[i], create=True):
                obj = rt.Cut("new225", 4527)
        traces = {}
        for flip in (False, True):

            def data(t):
                D = v34.choices(225, 873000 + 100 * i + t, off)
                if flip:
                    D = tuple([[-v for v in x] for x in block] for block in D)
                return tag, str(i), off, Mirror(obj, flip), D, bool(t % 2)

            p = play(f, data(0), None, 0, False)[0]
            for j in range(1, 5):
                r = data(j)
                history = start(r[3], r[4], r[5])[0]
                physical = [(y, [-v for v in x] if flip else x) for y, x in history]
                if not flip:
                    traces[j] = physical
                elif traces[j] != physical:
                    raise ValueError("physical prefix")
                v, pick = serve(f, r, p, model)
                a = v34.plan(v34.prefix(r, p))["v31"]
                base = run(f, r, p, a)[0]
                old = run(f, r, p, a, "legacy")[0]
                assert old == run(f, r, p, a, operation("open2"))[0]
                new = old if tag == "bits" else base
                results.append(
                    dict(
                        family=i + 1,
                        t=j,
                        flip=int(flip),
                        pick=pick,
                        retained=diff(new, base),
                        abs=diff(old, base),
                        router=diff(v, base),
                        over_retained=diff(v, new),
                    )
                )
    return results


def challenge():
    panels = {}
    for tag, off in product(["bits", "cuts"], [False, True]):
        key = tag + ("_random" if off else "_halton")
        records = test(tag, off)
        counts = {
            label: {
                k: v34.old.count(r[k] for r in records if r["flip"] == i)
                for k in ["abs", "router", "retained", "over_retained"]
            }
            for i, label in enumerate(["native", "mirror"])
        }
        panels[key] = dict(counts=counts, records=records)
        print(key, counts, flush=True)
    put(SRC / "mirror37.json", panels)


if __name__ == "__main__":
    challenge()
