"""The evaluator does not parse or execute Python outside the existing bounded interpreter."""

from .diagnose import *


def transform(src, b, u, v, rand, t):
    y = interpret(decode(src, "op"), list(b), list(u), list(v), list(rand), t)
    if type(y) != list or len(y) != len(b) or any(type(w) != int for w in y):
        raise ValueError("not an integer vector")
    return tuple(max(-1000, min(1000, w)) for w in y)


def state40(history, t):
    a = sorted(history, key=lambda p: p[0])
    return a[0][1], a[1 + t % min(5, len(a) - 1)][1], history[-1][1]


def signal(src, history, t):
    z = interpret(decode(src, "clock"), order([y for y, x in history]), t)
    if type(z) not in (int, bool):
        raise ValueError("scalar expected")
    return int(z)


def generate(word, history, r, t, tag, mode="normal"):
    b, u, v = state40(history, t)
    X = tuple(rankvec(b))
    for src in word:
        X = transform(src, X, rankvec(u), rankvec(v), r, t)
    return key(tag, [w / 200 for w in X])


def pick(code, history, t, mode):
    if mode == "single":
        return code["left"][:1]
    if mode == "noclock" or "clock" not in code:
        return code["left"]
    test = signal(code["clock"], history, t)
    if mode == "invert":
        test = not test
    return code["right"] if test else code["left"]


def apply40(code, history, r, t, tag, mode="normal"):
    word = pick(code, history, t, mode)
    return generate(word, history, r, t, tag)


@lru_cache(None)
def impossible():
    return frozenset(holes()["impossible_in_entire_bank"])


def breaks(before, z, t, tag):
    if tag == "bbob":
        return 0
    b, u, v = state40(before, t)
    return sum(
        x != w and "".join("+" if a >= 0 else "-" for a in (x, y, q)) in impossible()
        for x, y, q, w in zip(b, u, v, z)
    )


def rollout(row, start, code, seed, mode="normal", strict=False, stop=54):
    task = row[3]
    task.reset()
    seen = {x for _, x in start}
    assert len(seen) == len(start)
    a = list(start)
    stats = Counter()
    steps = []
    for t, rv in enumerate(seeds(len(start[0][1]), seed, stop - len(start))):
        ref = start if mode == "frozen" else a
        if code.get("hold") and mode != "fresh":
            rv0 = seeds(len(rv), seed, 1)[0]
        else:
            rv0 = rv
        try:
            z = apply40(code, ref, rv0, t if mode != "reset" else 0, row[0], mode)
        except Exception:
            if strict:
                raise
            stats["error"] += 1
            z = None
        found = z is not None and z not in seen
        if not found:
            stats["fallback"] += 1
            z = propose("random", ref, rv, t, row[0])
            for j in range(12):
                if z not in seen:
                    break
                z = propose(
                    "random",
                    ref,
                    seeds(len(rv), seed + 91000 + 100 * t + j, 1)[0],
                    t,
                    row[0],
                )
        assert z not in seen
        seen.add(z)
        val, cp = task.buy(list(z))
        assert tuple(cp) == z and np.isfinite(val)
        hit = val < view(a) - 1e-9
        cnt = breaks(ref, z, t, row[0]) if found else 0
        stats.update(
            calls=1,
            novel=int(cnt > 0),
            changed=cnt,
            win_new=int(hit and cnt > 0),
            direct=int(hit and found),
            random=int(hit and not found),
        )
        steps.append((found, cnt, hit))
        a.append((val, z))
    query_meter(row, stop - len(start))
    assert len(a) == len(seen) == stop
    return tuple(a), stats, steps


def sample40():
    for row, block, seed in development():
        start = block[1]
        near, cc = extend(row, start, "near", seed)
        yield row, start, seed, view(near), view(block[2])


def assess(code, suite):
    c = Counter()
    by = Counter()
    sig = []
    for row, start, seed, local, base in suite:
        a, v, steps = rollout(row, start, code, seed, strict=True)
        c.update(v)
        gain = diff(view(a), local)
        c.update(local=gain, old=diff(view(a), base))
        by[row[0]] += gain
        sig.append(digest([x for y, x in a[len(start) :]])[:12])
    return dict(summary=c, domains=by, trace=digest(sig))
