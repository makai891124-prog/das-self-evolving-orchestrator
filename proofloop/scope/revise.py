"""Propose tests from failures. Track scope rather than treating an old observation as wrong."""

from .lab import *


@lru_cache(None)
def fn(k):
    role = k.rstrip("0123456789")
    return decode(read(HERE / "ideas.json")[k]["text"], role)


def streams():
    orig = read(HERE / "cycles.json")
    data = {}
    for k, row in orig.items():
        if k.startswith("schedule") and "words" in row:
            data[k] = dict(variant="alter" + k[-1], words=row["words"])
    return data


def restore():
    paths = Counter(
        tuple(row["counter"]["prefix"])
        for row in read(HERE / "replay.json")
        if row["kind"] == "late"
    )
    out = {}
    for j, (path, _) in enumerate(paths.most_common()):
        w = [list(actions()).index(k) + int(k != "stay") for k in path]
        out["prior" + str(j)] = dict(variant=None, words=[w[-n:] for n in [1, 2, 3]])
    return out


def observe(row, recipe):
    n = 3 - row[2]
    u = recipe["variant"]
    return experiment(row, fn(u) if u else None, recipe["words"][n - 1])


def evaluate(test, records):
    yes = false = miss = 0
    for a, b in records:
        v = reject(test, a, b)
        yes += v
        false += int(v and a[-1] == b[-1])
        miss += int(not v and a[-1] != b[-1])
    return dict(n=len(records), reject=yes, false=false, miss=miss)


def develop(cache, live=False):
    data = replay(cache)
    recipes = {**streams(), **restore()}
    reference = [experiment(row, None, [0] * (3 - row[2])) for _, row in data]
    report = {}
    evidence = {}
    for k, recipe in recipes.items():
        evidence[k] = [observe(row, recipe) for _, row in data]
    book = {} if live else read(HERE / "revisions.json")
    for i in range(4):
        trials = reference + sum(evidence.values(), [])
        k = "judge" + str(i)
        msg = (
            "Write Python def reject(A,B): only. Claim concerns eventual final paid score after this exact intervention. A,B are nonempty lists of jointly ranked running best scores of identical length from different histories. Return True when evidence falsifies the claim that final scores agree. Older programs ignored length one, used arbitrary gaps, indexed out of bounds or invalidated ties that had a temporary split. Prior reports "
            + str([v for j, v in report.items() if j.startswith("judge")])
            + ". No imports, division, floats. At most two lines."
        )
        txt = request(
            LIVE36 if live else None, book, k, msg, 361002 + i, 90, 0.1 + 0.13 * i
        )
        try:
            report[k] = evaluate(decode(txt, "reject"), trials)
        except Exception as e:
            report[k] = dict(error=type(e).__name__)
        print(k, report[k], flush=True)
        k = "probe" + str(i)
        failed = [
            t
            for t, (kind, row) in enumerate(data)
            if kind == "pass_ok"
            and all(ys[t][0][-1] == ys[t][1][-1] for ys in evidence.values())
        ]
        dims = [(len(data[t][1][3].point), 3 - data[t][1][2]) for t in failed]
        msg = (
            "Write only Python def alter(q,t): transform list q of integers [-1000,1000], return list of integers with same length, caller clips. Applied at every step t=0,1,... Interventions changing parity, adding small numbers and doubling produced no refutation on residual ties with (dimension, original remaining steps) "
            + str(dims)
            + ". Invent a stronger perturbation to separate the final scores of two binary optimizers. Previously "
            + str([v for j, v in report.items() if j.startswith("probe")])
            + ". No imports, floats, division, or randomness. Use range, len, abs, sum, comparisons, if, list comprehensions. Three lines."
        )
        txt = request(
            LIVE36 if live else None, book, k, msg, 361202 + i, 128, 0.32 + i * 0.18
        )
        try:
            newfn = decode(txt, "alter")
            newdata = [experiment(row, newfn, [1] * (3 - row[2])) for kind, row in data]
            report[k] = dict(
                reopened=sum(newdata[t][0][-1] != newdata[t][1][-1] for t in failed),
                different=sum(a[-1] != b[-1] for a, b in newdata),
            )
            evidence[k] = newdata
        except Exception as e:
            report[k] = dict(error=type(e).__name__)
        print(k, report[k], flush=True)
    judges = {}
    for k, r in report.items():
        if k.startswith("judge") and "n" in r:
            obj = decode(book[k]["text"], "reject")
            judges[k] = evaluate(obj, reference + sum(evidence.values(), []))
    put(HERE / "revisions.json", book)
    put(HERE / "repair.json", dict(rounds=report, judges=judges))


if __name__ == "__main__":
    develop(Path(sys.argv[1]), len(sys.argv) > 2)
