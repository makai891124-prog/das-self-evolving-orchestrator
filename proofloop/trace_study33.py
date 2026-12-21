"""Post hoc action-specific traces. Never used by the frozen candidate."""

from .continuations.blind import *
from .bit_retest33 import dimension
from itertools import accumulate


def trace(f, r, prior):
    task = r[3]
    buy = task.buy
    seq = []

    def watch(q):
        y, x = buy(q)
        seq.append((-y, tuple(x)))
        return y, x

    with override.object(task, "buy", watch):
        v = replay(f, r, prior, 1)
    return seq, v


def trial(f, prior, group, switched):
    view = screen(group[0])
    alternatives = {}
    for k, fn in drafts()[0].items():
        m = changed(fn, view, prior)
        if m[0] == prior[0] and m[1] != prior[1]:
            alternatives.setdefault(m[1], k)
    if not alternatives:
        return
    cases = [group[0], group[1], switched]
    base = [trace(f, r, prior) for r in cases]
    for val, edit in alternatives.items():
        m = [prior[0], val]
        hidden = visible(view, prior) == visible(view, m)
        for j, r in enumerate(cases):
            a, loss = base[j]
            b, result = trace(f, r, m)
            flags = {
                t
                for t, v in enumerate(accumulate((q[0] for q in a), max), 1)
                if (v >= prior[1]) != (v >= val)
            }
            first = next(
                (t + 1 for t, (u, v) in enumerate(zip(a, b)) if u[1] != v[1]), 0
            )
            if first and not any(t < first for t in flags):
                raise ValueError("unexplained path")
            if not first and loss != result:
                raise ValueError("reward drift")
            yield dict(
                hidden=hidden,
                edit=edit,
                context=j,
                flags=flags,
                first=first,
                effect=bool(diff(loss, result)),
            )


def sample33(cache, tag, dev, off):
    f = policies()[0]
    if dev:
        cases = series32(tag, False, cache)
    else:
        cases = ((k, h, groups) for k, u, h, groups, extra in fresh(tag, off, cache))
    for name, h, groups in cases:
        old = play(f, h, None, 0, True)[0]
        for c, group in enumerate(groups):
            for z in trial(f, old, group, groups[1 - c][1]):
                yield dict(tag=tag, name=name, off=off, regime=c, **z)


def fit(rows):
    need = {i for i, r in enumerate(rows) if r["effect"]}
    keys = []
    while need:
        votes = Counter(t for i in sorted(need) for t in sorted(rows[i]["flags"]))
        t = min(votes, key=lambda k: (-votes[k], k))
        keys.append(t)
        need = {i for i in need if t not in rows[i]["flags"]}
    return keys


def audit33(data, keys):
    out = defaultdict(Counter)
    example = None
    for z in data:
        fired = bool(z["flags"].intersection(keys))
        complete = any(t < 18 for t in z["flags"])
        prefix = 14 in z["flags"]
        effect = z["effect"]
        for g in [
            "all",
            z["tag"],
            "hidden" if z["hidden"] else "visible",
            "step" + str(z["context"]),
        ]:
            out[g].update(
                cases=1,
                changes=int(effect),
                paths=int(bool(z["first"])),
                prefix_miss=int(effect and not prefix),
                skipped=int(not fired),
                miss=int(effect and not fired),
                excess=int(fired and not effect),
                complete_skip=int(not complete),
                complete_miss=int(effect and not complete),
                complete_excess=int(complete and not effect),
            )
        if example is None and effect and z["hidden"] and not z["context"]:
            example = dict(z, flags=sorted(z["flags"]))
    return dict(counts=out, sample=example)


def run(cache, dev):
    if seal() != read(ROOT / "freeze.json"):
        raise ValueError("sealed")
    bits = rt.Bits

    def valid(k, n, i):
        return bits(k, dimension(k, n), i)

    with override.object(rt, "Bits", valid):
        data = [
            z
            for tag in TAGS
            for off in ([False] if dev else [False, True])
            for z in sample33(cache, tag, dev, off)
        ]
    keys = fit(data) if dev else read(ROOT.parent / "traces33_dev.json")["selected"]
    report = audit33(data, keys)
    print(
        keys,
        report["counts"]["all"],
        report["counts"]["hidden"],
        report["sample"],
        flush=True,
    )
    put(
        ROOT.parent / ("traces33_dev.json" if dev else "traces33_test.json"),
        dict(selected=keys, **report),
    )


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2] == "dev")
