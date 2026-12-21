"""A model proposes record interventions and tests. Receipt labels are not supplied."""

from .history import *
from ..frames.study import request, decode, interpret
from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import product
import math


def encode(Y, v):
    vals = sorted(set(Y))
    return bisect_left(vals, v) + bisect_right(vals, v)


def recover(Y, s):
    a = sorted(set(Y))
    if s <= 0:
        return a[0] - max(abs(a[0]), 1)
    if s >= 2 * len(a):
        return a[-1] + max(abs(a[-1]), 1)
    if s % 2:
        return a[s // 2]
    return (a[s // 2 - 1] + a[s // 2]) / 2


def visible(view, m):
    x, y = view
    return (x, [encode(y, v) for v in y], m[0], encode(y, m[1]))


def edit(fn, args):
    u, s = interpret(fn, *args)
    if (
        type(u) is not list
        or len(u) != len(args[2])
        or any(type(k) != int or abs(k) > 1000 for k in u)
        or type(s) != int
        or abs(s) > 100000
    ):
        raise ValueError("bad vector length, integer or coordinate")
    return u, s


def signature(fn, args):
    v = interpret(fn, *args)
    if type(v) not in (int, bool):
        raise ValueError("integer expected")
    return int(v)


def claim(fn, a, b):
    z = order([-x for x in a + b])
    v = interpret(fn, z[:4], z[4:])
    if type(v) != bool:
        raise ValueError("boolean needed")
    return v


def sample(cache):
    f = policies()[0]
    for tag in TAGS:
        for name, h, series in series32(tag, False, cache):
            prior = play(f, h, None, 0, True)[0]
            for regime, group in enumerate(series):
                r = group[0]
                view = screen(r)
                yield tag, r, prior, view, table(f, r, prior)


def apply_edit(f, fn, case):
    tag, r, prior, view, a = case
    old = visible(view, prior)
    u, s = edit(fn, old)
    new = [u, prior[1] if s == old[3] else recover(view[1], s)]
    present = visible(view, new)
    if present == old:
        b = a
    else:
        b = table(f, r, new, a)
    return old, present, a, b


def metrics(data, feature=None, judge=None):
    count = Counter()
    for x, y, a, b in data:
        if feature and signature(feature, x) != signature(feature, y):
            continue
        if judge and not claim(judge, a, b):
            continue
        count.update(n=1, move=int(x[2] != y[2]), score=int(x[3] != y[3]))
        for k, v in contrast(a, b).items():
            count[k] += int(v)
    return dict(count)


SPEC = "X has 14 current coordinate lists and Y their 14 integer scores. u is one historical point, an integer list of the same length as X[0], coordinates between -1000 and 1000. s is its integer score. All scores use an order scale with gaps, higher better. "
TOOLS = {
    "edit": "def edit(X,Y,u,s): design a counterfactual to test which memory differences have consequences. Return an altered pair (point, score). You decide what to change. Preserve point length and coordinate bounds.",
    "signature": "def signature(X,Y,u,s): return one integer identifying interchangeable records BEFORE seeing consequences. Invent your own observable.",
    "equivalent": "def equivalent(A,B): return a boolean saying whether two records can be treated as interchangeable based on consequences. A and B are their resulting four action scores in the same order and units (higher better). Design your own principle. No access to the input records.",
}


def explore(cache, live=False):
    if live:
        LIVE.mkdir(exist_ok=True, parents=True)
    advice = read(ROOT / "advice.json")
    book = {} if live else read(ROOT / "drafts.json")
    population = list(sample(cache))
    f = policies()[0]
    data = []
    reports = {}
    for gen in range(6):
        for idx, (role, task) in enumerate(TOOLS.items()):
            k = role + str(gen)
            recent = [v for name, v in reports.items() if name.startswith(role)][-2:]
            context = str([a["observation"] for a in recent])[-550:]
            msg = (
                "Write only Python "
                + task
                + " "
                + (SPEC if idx < 2 else "")
                + " Prior evidence: 231 of 598 current ties had some different later consequence. "
                + advice["critic" + str(idx)]["answer"]
                + " Unlabeled experimental feedback "
                + context
                + " Try a different hypothesis. No imports, floats, /, randomness, keywords, lambda or external calls, up to 7 lines."
            )
            txt = request(
                LIVE if live else None,
                book,
                k,
                msg,
                81900 + gen * 3 + idx,
                232,
                0.17 + 0.118 * gen,
            )
            try:
                fn = decode(txt, role)
                if role == "edit":
                    trial = [apply_edit(f, fn, q) for q in population]
                    result = metrics(trial)
                    if result.get("move", 0) + result.get("score", 0) > 0:
                        data.extend(trial)
                elif role == "signature":
                    obs = [signature(fn, visible(q[3], q[2])) for q in population]
                    result = dict(
                        classes=len(set(obs)), covered=metrics(data, feature=fn)
                    )
                else:
                    result = dict(rows=len(data), accepted=metrics(data, judge=fn))
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:55])
            reports[k] = dict(role=role, observation=result)
            print(k, result, flush=True)
    put(ROOT / "drafts.json", book)
    put(ROOT / "feedback.json", reports)


if __name__ == "__main__":
    explore(Path(sys.argv[1]), len(sys.argv) > 2)
