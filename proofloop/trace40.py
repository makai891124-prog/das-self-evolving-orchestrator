"""Replay the first example of each registered type, with explicit raw objective values and edit counts."""

from .moves40.blind import *
from .review40 import review40


def replay(label, v):
    tag = label.split("_")[0]
    b, off, flip = map(int, v["key"].split("_"))
    i, j = v["i"], v["j"]
    example = next(x for x in inputs40(tag, b, bool(off), bool(flip)) if x[0] == i)
    _, task, seed = example
    f = policies()[0]
    p = play(f, task(0, 0), None, 0, False)[0]
    prefix = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
    start = base(f, p, prefix, fixed())[1]
    seed += 800 + j
    row = prefix[0]
    stages = read(HOME40 / "router.json")
    lex = vocab()
    pick40 = rank_vote(stages[-1]["weights"], extract(start), len(lex))
    code = lex[pick40]
    path, _, steps = rollout(row, start, code, seed)
    t = next(h for h, (ok, _, _) in enumerate(steps[:-1]) if ok)
    k = len(start) + t
    assert k + 1 == v["at"]
    hist = path[:k]
    val, point = path[k]
    assert inspect40(row, hist, path[k], lex, seed, t) == {
        a: x for a, x in v.items() if a not in ("key", "i", "j")
    }
    best0, other, last = state40(hist, t)
    changed = [i for i, (x, y) in enumerate(zip(best0, point)) if x != y]
    broken = (
        [u for u in changed if min(best0[u], other[u], last[u]) > 0 and point[u] < 0]
        if tag != "bbob"
        else []
    )
    assert int(bool(broken)) == v["breaks"]
    if tag != "bbob":
        task = row[3]
        task.reset()
        now = state40(path[: k + 1], t + 1)[0]
        # Even including previously paid points, no better single-coordinate option is missed.
        single = min(
            [view(path[: k + 1])]
            + [task.buy(list(onebit(now, h)))[0] for h in range(len(now))]
        )
        assert float(f"{single:.8g}") == v["scores"][-1]
        query_meter(row, len(now))
    extra = None
    if v["wide"]:
        state = hist + ((val, point),)
        cover = state40(state, t + 1)[0]
        opts = []
        task.reset()
        for idx, rule in enumerate(lex):
            for draw, rv in enumerate(seeds(len(point), seed + 670000, 2)):
                rnd = seeds(len(point), seed, 1)[0] if rule.get("hold") else rv
                candidate = apply40(rule, state, rnd, t + 1, tag)
                if candidate in {x for y, x in state}:
                    continue
                loss, actual = task.buy(list(candidate))
                if loss == v["scores"][4]:
                    opts.append(
                        dict(
                            word=idx,
                            draw=draw,
                            cells=[
                                j
                                for j, (x, y) in enumerate(zip(cover, actual))
                                if x != y
                            ],
                            bought=next(
                                (
                                    s + 1
                                    for s, (_, z) in enumerate(path)
                                    if z == candidate
                                ),
                                None,
                            ),
                        )
                    )
        assert opts and all(len(m["cells"]) > 1 for m in opts)
        extra = dict(optimal=opts, deployed_next=path[k + 1][0], final=view(path))
    return dict(
        case=[tag, v["key"], i, j],
        word=pick40,
        step=k + 1,
        dimension=len(point),
        edited=changed,
        opportunity=extra,
        impossible_before=broken,
        loss=v["scores"][:5],
        best_one_flip=v["scores"][5] if tag != "bbob" else None,
    )


if __name__ == "__main__":
    assert freeze40() == read(HOME40 / "seal.json")
    report = {k: replay(k, v) for k, v in review40()["examples"].items()}
    put(SRC / "trace40.json", report)
    print(len(report), "witnesses verified")
