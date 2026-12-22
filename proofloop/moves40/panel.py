"""New instances only. The bank and training receipts are fixed across both panels."""

from .fit import *
from sklearn.datasets import load_iris

AREAS = ("bits", "bbob", "cuts", "digits", "iris")


@lru_cache(None)
def flowers():
    return np.rint(load_iris().data * 10).astype(np.int64)


class Cover(Glyph):
    """A selected flower covers itself and its k nearest neighbors. Minimize missed rows then set size."""

    def __init__(self, n, k, seed):
        self.d = n
        a = flowers()[Random(seed).sample(range(150), n)]
        d = ((a[None, :, :] - a[:, None, :]) ** 2).sum(axis=2)
        self.bags = []
        for j, row in enumerate(d):
            row[j] = -1
            self.bags.append(
                sum(1 << i for i in sorted(range(n), key=lambda i: row[i])[: k + 1])
            )
        self.reset()

    def buy(self, q):
        self.n += 1
        c = 0
        chosen = 0
        for x, m in zip(q, self.bags, strict=True):
            if x >= 0:
                c |= m
                chosen += 1
        return (self.d - c.bit_count()) * (self.d + 1) + chosen, [
            5 if x >= 0 else -5 for x in q
        ]

    def finish(self, paid):
        assert len(paid) == self.n == 18
        return min(v for v, x in paid) / self.d


def inputs40(tag, batch, off, flip):
    for i in range(dict(bits=25, bbob=24, cuts=8, digits=10, iris=10)[tag]):
        s = 113000000 + batch * 1000000 + AREAS.index(tag) * 100000 + i * 1000
        dim = [5, 8][batch]

        def make(c):
            ins = 9310 + 20 * batch + c
            if tag == "bits":
                return RT.Bits(i + 1, [36, 81][batch], ins)
            if tag == "bbob":
                return RT.Black(i + 1, dim, ins)
            if tag == "digits":
                return Glyph(np.flatnonzero(digits().target == i)[117 + 10 * batch + c])
            if tag == "iris":
                return Cover([54, 90][batch], 3 + i, s + c)
            n = 50 + 4 * i + 10 * batch
            graphs = [
                lambda: nx.powerlaw_cluster_graph(n, 2, 0.45, seed=s + c),
                lambda: nx.barabasi_albert_graph(n, 3, seed=s + c),
                lambda: nx.random_regular_graph(4 + batch * 2, n, seed=s + c),
                lambda: nx.random_partition_graph(
                    [n // 2, n // 2], 0.27, 0.07, seed=s + c
                ),
            ]
            with override.object(nx, "graph40", graphs[i % 4], create=True):
                return RT.Cut("graph40", s + c)

        targets = [make(j) for j in range(5)]
        if flip:
            targets = [Mirror(x, True) for x in targets]

        def task(c, j):
            a = targets[c]
            d = dim if tag == "bbob" else a.d
            query = v34.choices(d, s + 100 * c + j, off)
            if flip:
                query = tuple([[-x for x in v] for v in q] for q in query)
            return tag, str(i), off, a, query, bool(j % 2)

        yield i, task, s


def freeze40():
    assert j39.freeze() == read(ROOT / "freeze.json")
    files = list(HOME40.glob("*.py")) + [
        HOME40 / "plan.md",
        ROOT / "freeze.json",
        SRC / "binary39.json",
        SRC / "witness39.json",
        SRC / "review39.json",
    ]
    files += [
        HOME40 / (s + ".json")
        for s in (
            "advice",
            "gaps",
            "sources",
            "feedback",
            "motifs",
            "second",
            "pool",
            "index",
            "integrated",
            "recurrence",
            "paths",
            "selection",
            "router",
            "disproof",
        )
    ]
    files.extend(ROOT / (t + str(b) + ".json") for t in DOMAINS for b in [0, 1])
    return {
        f.relative_to(SRC)
        .as_posix(): sha256(f.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for f in sorted(files)
    }


def challenge40():
    # Use actual generated attacks first. If they leave a collision, vary inputs and search for a separating witness.
    selection = read(HOME40 / "selection.json")
    bank = selection["stress"]["order"]
    test = [selection["candidates"][k]["code"] for k in bank]
    pending = [tuple(q) for q in selection["stress"]["unresolved"]]
    report = {}
    for tag in ("bits", "bbob"):
        resolved = {}
        for i in range(120):
            seed = 900000 + i
            r = Random(seed)
            t = i % 24
            h = tuple(
                (r.randrange(35), key(tag, [r.uniform(-5, 5) for j in range(9)]))
                for _ in range(24)
            )
            rv = seeds(9, seed, 1)[0]
            vals = [apply40(c, h, rv, t, tag) for c in test]
            for a, b in pending:
                if vals[a] != vals[b]:
                    resolved.setdefault(
                        f"{a}_{b}", dict(seed=seed, t=t, outputs=[vals[a], vals[b]])
                    )
        report[tag] = resolved
    print("Separated", [(t, list(x)) for t, x in report.items()])
    put(HOME40 / "disproof.json", report)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        put(HOME40 / "seal.json", freeze40())
    else:
        challenge40()
