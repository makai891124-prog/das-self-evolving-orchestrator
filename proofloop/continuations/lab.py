"""Falsify the model's notion of interchangeable on continuation trials."""

from .forge import *
from ..frames.bench import baseline, route, candidate
import re, ast


def incumbent(x):
    return route(candidate(), x, baseline(x)[0])


@lru_cache(None)
def drafts():
    feedback = read(ROOT / "feedback.json")
    raw = read(ROOT / "drafts.json")
    edits = {}
    judges = {}
    for k, r in feedback.items():
        role = r["role"]
        if "error" in r["observation"]:
            continue
        fn = decode(raw[k]["text"], role)
        if role == "edit":
            edits[k] = fn
        if role == "equivalent":
            judges.setdefault(ast.dump(fn), (k, fn))
    return edits, list(judges.values())


def player(f, r, legacy=False):
    view = screen(r)
    memo = {}

    def run(m):
        x = visible(view, m)
        key = (tuple(x[2]), x[3] if legacy else m[1])
        if key not in memo:
            memo[key] = table(f, r, m, next(iter(memo.values()), None))
        return x, memo[key]

    return run


def changed(fn, view, prior):
    x = visible(view, prior)
    u, s = edit(fn, x)
    y = prior[1] if s == x[3] else recover(view[1], s)
    return [u, y]


def contexts(f, old, now, later, switched, legacy=False):
    edits, judges = drafts()
    judge = judges[0][1]
    games = [player(f, r, legacy) for r in [now, later, switched]]
    view = screen(now)
    base = [play(old) for play in games]
    for k, fn in edits.items():
        other = changed(fn, view, old)
        alt = [play(other) for play in games]
        flags = [claim(judge, u[1], v[1]) for u, v in zip(base, alt)]
        x, y = base[0][0], alt[0][0]
        yield dict(
            edit=k,
            x=x,
            y=y,
            real=(x != y),
            same=flags,
            choices=[contrast(a[1], b[1]) for a, b in zip(base, alt)],
            outcomes=[[a[1], b[1]] for a, b in zip(base, alt)],
        )


def load_dev(cache, legacy):
    f = policies()[0]
    report = []
    for tag in TAGS:
        for name, h, series in series32(tag, False, cache):
            old = play(f, h, None, 0, True)[0]
            for c, group in enumerate(series):
                for d in contexts(f, old, group[0], group[1], series[1 - c][1], legacy):
                    d.update(tag=tag, name=name, regime=c)
                    report.append(d)
    return report


def describe(data):
    counts = Counter()
    for r in data:
        if not r["real"]:
            continue
        a, b, c = r["same"]
        counts["different"] += 1
        counts["accepted_now"] += a
        counts["lost_same"] += a and not b
        counts["lost_other"] += a and not c
        counts["lost_either"] += a and not (b and c)
        counts["lost_after_two"] += a and b and not c
        counts["passed_two"] += a and b
        counts["always"] += a and b and c
        counts["now_hidden_conflict"] += a and any(
            x["incompatible"] for x in r["choices"][1:]
        )
        counts["incompatible"] += any(x["incompatible"] for x in r["choices"])
    return dict(counts)


def generate(cache, legacy=False):
    data = load_dev(cache, legacy)
    total = describe(data)
    print(total, flush=True)
    witness = next(
        (
            r
            for r in data
            if r["real"]
            and r["same"][0]
            and any(x["incompatible"] for x in r["choices"][1:])
        ),
        None,
    )
    summary = {k: describe([r for r in data if r["edit"] == k]) for k in drafts()[0]}
    put(
        ROOT / ("lab.json" if legacy else "lab_exact.json"),
        dict(
            total=total,
            by_edit=summary,
            witness=(
                {k: v for k, v in witness.items() if k not in ("x", "y")}
                if witness
                else None
            ),
        ),
    )
    put(cache / ("training33.json" if legacy else "corrected33.json"), data)


if __name__ == "__main__":
    generate(Path(sys.argv[1]), len(sys.argv) > 2)
