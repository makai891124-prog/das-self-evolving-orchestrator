"""Control policies. In the reduced menu the fourth slot duplicates the first."""

from .learn import *


def restricted(r):
    # Recompute action scores without observing the excluded column or row.
    t = r["table"]
    u = [t[a][b] for a in range(3) for b in range(3)]
    ids = [0, 1, 2, 0]
    return dict(
        r,
        mid=[r["mid"][a] for a in ids],
        table=[[sum(cmp(t[a][b], v) for v in u) for b in ids] for a in ids],
    )


def one_column(data):
    # A strong single observation at the midpoint, with the entire old grid for fitting.
    best = None
    for a in range(4):
        X = np.array([expanded(r["mid"][a]) for r in data])
        V = np.array([r["table"][a] for r in data])
        W = np.sign(V - np.array([r["table"][0][0] for r in data])[:, None])
        Z = tree(X, W, 1, 30, list(range(X.shape[1])), a)
        net = int(sum(row[descend(Z, x)] for x, row in zip(X, W)))
        if best is None or net > best[0]:
            h = [a, 0, 1, 2, 3]
            h[a + 1] = Z
            best = (net, h)
    return best


def run(folder):
    data = grid(folder)
    src, tgt = [[restricted(r) for r in data if r["idx"][1] == b] for b in (0, 1)]
    seq, mem, _ = optimize(src, "full", True)
    rest, _, trace = optimize(tgt, "full", True, seq[-1], mem)
    net, h = one_column(data)
    print(net, h)
    put(
        HOME / "withdraw.json",
        dict(restricted=rest[-1], single=h, fit_net=net, trace=trace),
    )


if __name__ == "__main__":
    run(Path(sys.argv[1]))
