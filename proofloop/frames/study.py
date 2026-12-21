"""Local model writes perturbations, observable dimensions and paired evidence tests."""

from .adviser import ROOT32, LIVE, FACTS
from ..condition_confirm import *
from itertools import product


def histories():
    return [r["x"][1] + [r["x"][3]] for r in rows()]


def order(z):
    index = {k: i for i, k in enumerate(sorted(set(z)))}
    return [index[k] for k in z]


def transform(f, z):
    t = interpret(f, z)
    if (
        type(t) not in (tuple, list)
        or len(t) != len(z)
        or any(type(v) != int or abs(v) > 10**9 for v in t)
    ):
        raise ValueError("bad score vector")
    return list(t)


def observable(f, z):
    v = interpret(f, z)
    if type(v) not in (bool, int):
        raise ValueError("need one integer label")
    return int(v)


def vote(f, x):
    b = interpret(f, *x)
    if type(b) != bool:
        raise ValueError("bool required")
    return b


def probes(f):
    # Only unambiguous dominance examples produce training feedback.
    hits = Counter()
    first = {}
    for a, b, r, s, c, d in product(
        (-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (1, 2), (1, 2)
    ):
        args = (a, b, r, s, c, d)
        yes = vote(f, args)
        if b > a and c == d:
            key = "matched_gain"
        elif b <= a and d >= c:
            key = "no_gain"
        else:
            key = "tradeoff"
        hits[key + "_" + str(yes)] += 1
        if (key == "no_gain" and yes) or (key == "matched_gain" and not yes):
            first.setdefault(key, args)
    return dict(cases=dict(hits), witness=first)


def evolve(live=False):
    adviser = read(ROOT32 / "advice.json")
    book = {} if live else read(ROOT32 / "code.json")
    data = histories()
    log = {}
    changes = {}
    classes = {}
    guidance = {
        "change": "def change(z): given 15 integer scores, return a different list of 15 integers that should mean the same thing to you. Invent a varied, even nonlinear, stress test. Do not use the identity.",
        "signal": "def signal(z): z is 14 current integer observations followed by one old score. Larger is better. Design one expressive integer observable that might determine when to pay for rechecking the old point. Avoid constant answers.",
        "claim": "def claim(a,b,r,s,c,d): a and b are realized scores of old and new policies on the SAME task. Higher is better. r,s are the scores of rivals selected respectively by those policies. c,d are the respective total expenditures of old and new. Return a bool accepting a demonstrated strict gain. Design an evidence principle that resists spurious progress.",
    }
    for gen in range(6):
        for role in guidance:
            summary = str([(k, v) for k, v in log.items() if k.startswith(role)][-2:])[
                -680:
            ]
            advice = adviser["critic" + str(0 if role != "claim" else 1 + gen % 2)][
                "answer"
            ]
            prompt = (
                "Write only "
                + guidance[role]
                + " Python integers, no floats, no /, no imports, no random or keyword arguments. At most 9 lines. "
                + FACTS
                + " Independent local critic: "
                + advice
                + " Your previous experimental results "
                + summary
                + " Invent a different approach if repeated or invalid."
            )
            k = role + str(gen)
            txt = request(
                LIVE if live else None,
                book,
                k,
                prompt,
                72111 + 3 * gen + list(guidance).index(role),
                234,
                0.17 + 0.115 * gen,
            )
            try:
                f = decode(txt, role)
                if role == "change":
                    vectors = [transform(f, z) for z in data]
                    keep = sum(order(x) == order(y) for x, y in zip(data, vectors))
                    moved = sum(x != y for x, y in zip(data, vectors))
                    result = dict(retained_order=keep, altered=moved)
                    if keep == len(data) and moved:
                        changes[k] = vectors
                elif role == "signal":
                    v = [observable(f, z) for z in data]
                    count = len(set(v))
                    drift = {
                        c: sum(a != observable(f, z) for a, z in zip(v, ys))
                        for c, ys in changes.items()
                    }
                    result = dict(
                        distinct=count,
                        duplicate=next((c for c, z in classes.items() if z == v), None),
                        drift=drift,
                    )
                    classes[k] = v
                else:
                    result = probes(f)
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:60])
            log[k] = dict(code=txt[:230], result=result)
            print(k, result, flush=True)
    put(ROOT32 / "code.json", book)
    put(ROOT32 / "rounds.json", log)


if __name__ == "__main__":
    evolve(len(sys.argv) > 1)
