"""After the freeze, remove edits from a generated word and keep the original clock."""

from .scope.blind import *
from .stream_route import SRC


def matrix(rec):
    # Use the longest observed policy and the untouched trajectory at identical instants.
    n = rec["n"]
    j = max(
        range(len(menu())), key=lambda j: len(list(menu().values())[j]["words"][n - 1])
    )
    r = list(menu().values())[j]
    h = len(r["words"][n - 1])
    a = rec["results"][j]
    b = rec["shadow"]["delay"]
    key = "".join(str((m >> (d - 1)) & 1) for m, d in [(a, n), (b, h), (a, h)])
    return key, r


def counter(row, recipe, reference):
    f, r, pos, x, y = row
    n = 3 - pos
    word = recipe["words"][n - 1]
    size = len(word)
    obj = edited(recipe["variant"])

    # Binary decision per time slot. Input 0 restores the unmodified proposal.
    @lru_cache(None)
    def transition(side, t, point, ceiling, paid, q, on):
        query = transform(obj, word[t] if on else 0, t, n, list(q))
        loss, z = r[3].buy(query)
        m, p = advance(f, 15 + pos + t, [list(point), ceiling], -loss, z)
        return tuple(m[0]), m[1], max(paid, -loss), tuple(p)

    r[3].reset()

    def trace(s, i, mask):
        p = (tuple(s.point), s.ceiling, s.paid, tuple(s.proposal))
        ys = []
        for t in range(size):
            p = transition(i, t, *p, (mask >> t) & 1)
            ys.append(p[2])
        return ys

    out = {}
    for bits in range(1 << size):
        out[bits] = mask(trace(x, 0, bits), trace(y, 1, bits))
    if out[0] != (reference["shadow"]["delay"] & ((1 << size) - 1)):
        raise ValueError("default")
    j = list(menu().values()).index(recipe)
    if out[(1 << size) - 1] != reference["results"][j]:
        raise ValueError("program")
    frontier = []
    for t in range(size):
        if (out[0] >> t) & 1:
            continue
        valid = [k for k in range(1 << (t + 1)) if (out[k] >> t) & 1]
        if not valid:
            continue
        w = min(valid, key=lambda k: k.bit_count())
        frontier.append(
            dict(
                step=t + 1,
                edits=[i + 1 for i in range(t + 1) if (w >> i) & 1],
                witnesses=len(valid),
            )
        )
    terminal = [k for k, v in out.items() if v >> (size - 1)]
    unstable = sum(
        not out[k | (1 << i)] >> (size - 1)
        for k in terminal
        for i in range(size)
        if not k >> i & 1
    )
    if not terminal or 0 in terminal:
        raise ValueError("not an interaction")
    calls = transition.cache_info().misses
    transition.cache_clear()
    return dict(
        frontier=frontier,
        calls=calls,
        negative_edges=unstable,
        terminal=len(terminal),
        masks=list(out.values()),
    )


def run(cache):
    hist = Counter()
    tests = {}
    for tag in TAGS:
        for k, v in read(HERE / (tag + ".json")).items():
            for row in v["scope"]["log"]:
                pattern, recipe = matrix(row)
                hist[pattern] += 1
                if pattern == "001":
                    tests.setdefault((tag, k), {})[tuple(row["loc"])] = row
    log = []
    for (tag, key), targets in tests.items():
        f = policies()[0]
        for family, u, h, groups, _ in fresh36(
            tag, int(key[:2]), "random" in key, cache
        ):
            if not any(loc[:2] == (family, u) for loc in targets):
                continue
            p = play(f, h, None, 0, True)[0]
            for j, k, r, a, b, _ in boundaries(f, p, groups[0], groups[1][1]):
                loc = (family, u, j, k)
                if loc not in targets:
                    continue
                old = targets[loc]
                data = counter((f, r, *next(cases(a, b))), matrix(old)[1], old)
                log.append(dict(tag=tag, key=key, loc=loc, n=old["n"], **data))
        print(tag, key, len(log), flush=True)
    assert len(log) == hist["001"]
    put(SRC / "pared_results.json", dict(hist=hist, records=log))


if __name__ == "__main__":
    run(Path(sys.argv[1]))
