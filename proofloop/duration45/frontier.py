"""Select the best net record that has at least one necessary reopening in past tests."""

from .induce import *


def run():
    rows = data(None)
    past = []
    oob = []
    for i in range(5):
        block = [r for r in rows if r[0] == i]
        if i:
            for _, idx, opts, w, l in block:
                oob.append(
                    [
                        idx,
                        [(c, predict(net, x), predict(rare, x)) for c, x, y in opts],
                        w,
                        l,
                    ]
                )
        past.extend(block)
        if i < 4:
            net = grow_forest([z for _, idx, opts, w, l in past for z in opts], True)
            rare = grow_forest(
                [
                    (c, x, int(y > 0 and not w & audit.MONO))
                    for _, idx, opts, w, l in past
                    for c, x, y in opts
                ],
                True,
            )
    records = []
    for weight in (0, 1, 2, 4, 8, 16, 32, 64, 128):
        cases = [
            (idx, [(c, y + weight * z) for c, y, z in pts], w, l)
            for idx, pts, w, l in oob
        ]
        for t in list(range(-100, 161, 10)) + [200, 300, 500, 800, 1200, 2400, 4800]:
            entry = grade(cases, t)
            entry.update(weight=weight)
            records.append(entry)

    def value(q):
        return q["result"][0] - q["result"][1]

    def choose(n):
        return max(
            (q for q in records if q["necessary"] >= n),
            key=lambda q: (value(q), q["necessary"], -q["actions"]),
        )

    frontier = [choose(i) for i in range(1 + max(q["necessary"] for q in records))]
    selected = frontier[min(1, len(frontier) - 1)]
    print("TRADE45", frontier[0], selected, frontier[-1])
    put(ROOT / "trade.json", dict(frontier=frontier, selected=selected))


if __name__ == "__main__":
    run()
