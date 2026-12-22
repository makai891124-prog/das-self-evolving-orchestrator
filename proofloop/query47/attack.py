"""Seek cheaper replacements for a newly invented observation on the old corpus."""

from .learn import *


def attack(folder):
    rows = history(folder)
    final = read(HERE / "updates.json")[-1]
    model = final["model"]
    focus = [r for r in rows if query(model, r["x"])]
    q = query(model, focus[0]["x"])
    assert all(query(model, r["x"]) == q for r in focus)
    X = np.array([r["x"] for r in focus])
    G = Language(X, [["id", i, i] for i in range(X.shape[1])])
    W = np.array(list(map(wave, focus)))
    ids = [assignment(model, r) % 3 for r in focus]
    imitator, _ = search(G, np.eye(3, dtype=int)[ids], W)
    Y = np.array([r["y"][3 * q : 3 * q + 3] for r in focus])
    refit, _ = search(G, Y, W)
    counter = []
    hits = {}
    for rule in (imitator, refit):
        a = [choose(rule, x) for x in X]
        gap = Y[np.arange(len(a)), ids] - Y[np.arange(len(a)), a]
        hits[str(rule)] = dict(
            same=sum(int(i == j) for i, j in zip(a, ids)),
            up=int((gap > 0).sum()),
            down=int((gap < 0).sum()),
            net=int(gap.sum()),
        )
        counter.append(
            [
                [focus[i]["idx"], int(ids[i]), int(a[i]), int(gap[i])]
                for i in np.where(gap < 0)[0][:5]
            ]
        )
    # Deliberately target the best trained route other than the two branch starts.
    extra = max(final["log"][2:], key=lambda d: d["rank"])["model"]
    no_model = propose(rows, True)
    alt = dict(
        imitate=imitator,
        refit=refit,
        diagnosis=hits,
        examples=counter,
        extra=extra,
        unassisted=no_model["model"],
        activated=len(focus),
        observations=sum(r["views"] for r in final["log"]),
    )
    put(HERE / "attacks.json", alt)
    print("ATTACK47", hits, no_model["model"])


if __name__ == "__main__":
    attack(Path(sys.argv[1]))
