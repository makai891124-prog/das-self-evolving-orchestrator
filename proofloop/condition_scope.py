"""Let each model proposal jointly choose its scope, action and opponent.
Only earlier paired development histories are visible during feedback.
"""

from .conditions.blind import *

HERE = ROOT31.parent / "scope31"
GUIDE = """You design a falsifiable research claim and decide where to apply it. Our repaired policy wins overall when prior memory is free, loses after a goal shift and loses to two fresh local restarts when history costs extra. Investigate when history helps or hurts at the same 18 current calls with the same already-paid record. Actions 0 forget, 1 reuse unchanged, 2 pay to check, 3 local. Output only def experiment(X,Y,u,s): in Python. Return [] where you make no claim. On a subset YOU choose, return [winner, rival], two different integer action IDs predicting lower final loss. Use your own conditions based ONLY on the inputs. Try a new and informative contrast, avoid trivial always-on and repeats. No imports, randomness, floats, methods, / or keywords. """


def pair(fn, x):
    v = interpret(fn, *x)
    if (
        type(v) not in (tuple, list)
        or len(v) not in (0, 2)
        or any(type(k) != int or not 0 <= k < 4 for k in v)
        or len(set(v)) != len(v)
    ):
        raise ValueError("need [] or two distinct legal actions")
    return tuple(v)


def report(rr, decisions):
    groups = defaultdict(Counter)
    for r, p in zip(rr, decisions, strict=True):
        if not p:
            continue
        a, b = p
        y = diff(r["loss"][a], r["loss"][b])
        for g in ("total", r["world"], r["domain"], str(p)):
            groups[g][y] += 1
    return {g: [v[1], v[-1], v[0]] for g, v in groups.items()}


def propose(folder=None):
    HERE.mkdir(exist_ok=True)
    attempts = {}
    texts = {} if folder else read(HERE / "research.json")
    rr = rows()
    seen = {}
    for t in range(8):
        key = "scope" + str(t)
        info = list(attempts.items())[-2:]
        msg = (
            GUIDE
            + INPUT
            + " Most recent claims and observed wins, losses, ties on previous experiments: "
            + str(info)[-1200:]
        )
        txt = request(folder, texts, key, msg, 39103 + t, 261, 0.26 + 0.1 * t)
        try:
            fn = decode(txt, "experiment")
            code = tuple(pair(fn, r["x"]) for r in rr)
            score = report(rr, code)
            eligible = any(code) and not all(code) and code not in seen
            outcome = dict(evidence=score, eligible=eligible, duplicate=seen.get(code))
            seen.setdefault(code, key)
        except Exception as e:
            outcome = dict(error=type(e).__name__ + " " + str(e)[:80])
        attempts[key] = dict(proposal=txt[:420], result=outcome)
        print(key, outcome, flush=True)
    put(HERE / "research.json", texts)
    put(HERE / "designs.json", attempts)


if __name__ == "__main__":
    propose(GPU if len(sys.argv) > 1 else None)
