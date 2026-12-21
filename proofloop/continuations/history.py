"""Reconstruct intervention branches. No hand labelled pairs are stored."""

from ..frame_retest import (
    Counter,
    defaultdict,
    series32,
    rankvec,
    play,
    step,
    start,
    scalar,
    diff,
    policies,
    order,
    override,
    sha256,
    ROOT32,
    check,
    read,
    put,
    Path,
    sys,
)
from .questions import ROOT, LIVE, NEWS

TAGS = ("bits", "bbob", "cuts", "routes")


def traced(f, r, old, shift):
    log = []
    task = r[3]
    buy = task.buy

    def track(q):
        v = buy(q)
        log.append(v)
        return v

    with override.object(task, "buy", track):
        mem, a, loss, path = play(f, r, old, shift, False)
    # Recover the unshifted score of the actual surviving observation.
    i = max(range(18), key=lambda k: (scalar(log[k][0] + shift), k))
    y, x = log[i]
    if mem != [rankvec(x), scalar(y + shift)]:
        raise ValueError("state mismatch")
    return [mem[0], -y], loss, path, a


def replay(f, r, prior, a):
    # Only compare raw scores, including the carried point when requested.
    task = r[3]
    paid, arms = start(task, r[4], r[5])
    if a == 3:
        paid.extend(task.buy(x) for x in arms[int(r[5])][1:5])
        return task.finish(paid)
    state = [prior[0], 0] if a == 1 else []
    best = prior[1] if a == 1 else None
    for t in range(18):
        y, x = paid[t]
        v = -y
        rel = 0 if best is None else int(v > best) - int(v < best)
        if state:
            state = [state[0], 0]
        state, q, _ = step(f, rankvec(x), rel, t, state)
        if best is None or v >= best:
            best = v
        if 13 <= t < 17:
            if a == 2 and t == 13:
                q = [u / 200 for u in prior[0]]
            paid.append(task.buy(q))
    return task.finish(paid)


def screen(r):
    paid = start(r[3], r[4], r[5])[0]
    return [rankvec(x) for y, x in paid], [-y for y, x in paid]


def input_of(screen, m):
    X, Y = screen
    ranks = order(Y + [m[1]])
    return [X, ranks[:-1], m[0], ranks[-1]]


def table(f, r, m, share=None):
    return [
        replay(f, r, m, a) if share is None or a in (1, 2) else share[a]
        for a in range(4)
    ]


def wins(v):
    return {a for a, z in enumerate(v) if diff(z, min(v)) == 0}


def contrast(a, b):
    return dict(
        any_change=any(diff(x, y) for x, y in zip(a, b)),
        best_changed=bool(diff(min(a), min(b))),
        set_changed=wins(a) != wins(b),
        incompatible=wins(a).isdisjoint(wins(b)),
    )


def inspect32(tag, cache):
    if check() != read(ROOT32.parent / "retest32.json"):
        raise ValueError("seal")
    f = policies()[0]
    old = read(ROOT32.parent / ("rep32_" + tag + ".json"))
    report = {}
    for off in [False, True]:
        counts = Counter()
        examples = {}
        for family, h, seq in series32(tag, off, cache):
            shifts = (0, 100000, -100000)
            priors = [play(f, h, None, t, False)[0] for t in shifts]
            for regime, group in enumerate(seq):
                for j, r in enumerate(group):
                    hist = [traced(f, r, pre, t) for pre, t in zip(priors, shifts)]
                    counts["trials"] += 1
                    indices = [i for i in [1, 2] if hist[i][2] != hist[0][2]]
                    if not indices:
                        continue
                    # One contrast per affected row, positive shift first, before inspecting outcomes.
                    k = indices[0]
                    (a, p, _, ca), (b, q, _, cb) = hist[0], hist[k]
                    tie = not diff(p, q)
                    counts.update(
                        affected=1,
                        tied=int(tie),
                        old_action_change=int(ca != cb),
                        record_changed=int(a != b),
                    )
                    any_late = False
                    for cross in (0, 1):
                        future = seq[regime ^ cross][(j + 1) % 4]
                        label = "other" if cross else "same"
                        A = table(f, future, a)
                        B = table(f, future, b, A) if b != a else A
                        z = contrast(A, B)
                        any_late |= z["any_change"]
                        for name, t in z.items():
                            counts[label + "_" + name] += int(t)
                            counts[label + "_tied_" + name] += int(tie and t)
                        if tie and z["any_change"] and label not in examples:
                            examples[label] = dict(
                                family=family,
                                regime=regime,
                                round=j,
                                shift=shifts[k],
                                now=p,
                                nextA=A,
                                nextB=B,
                            )
                    counts["tie_later_changed"] += int(tie and any_late)
        if counts["affected"] != old[str(off)]["all"]["quantized_queries"]:
            raise ValueError("v32 replay")
        report[str(off)] = dict(counts=counts, examples=examples)
        print(tag, off, counts, flush=True)
    put(ROOT / ("prior_" + tag + ".json"), report)


if __name__ == "__main__":
    inspect32(sys.argv[1], Path(sys.argv[2]))
