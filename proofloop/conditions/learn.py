"""Interpret self-written comparisons. All training outcomes stay outside the decision interface."""

from .challenge import *
from itertools import combinations
import ast


@lru_cache(None)
def bank():
    programs = read(ROOT31 / "recovery.json")["programs"]
    book = {**read(ROOT31 / "proposals.json"), **read(ROOT31 / "retry.json")}
    return {
        k: (v["role"], decode(book[k]["text"], v["role"]))
        for k, v in programs.items()
        if "error" not in v["report"]
    }


def value(k, x):
    role, f = bank()[k]
    return checked(f, x, role)


def sig(keys, x):
    return str([value(k, x) for k in keys])


@lru_cache(None)
def endorse(k, z):
    if not z:
        return False
    return interpret(bank()[k][1], list(z)) is True


def signature(values, idx, keys):
    return str([values[k][idx] for k in keys])


def fit(rr, values, indices, keys, menu, gate, custom=None):
    groups = defaultdict(list)
    for i in indices:
        groups[signature(values, i, keys)].append(i)
    leaves = {}
    for label, g in groups.items():
        arms = range(4) if not menu else values[menu][g[0]]
        votes = {}
        for a in arms:
            # Require the same accepted direction in both futures, without
            # providing an environment label to the acting policy.
            z = {
                t: tuple(
                    diff(rr[i]["loss"][a], rr[i]["loss"][rr[i]["base"]])
                    for i in g
                    if rr[i]["world"] == t
                )
                for t in ("stable", "shifted")
            }
            if custom:
                if not custom(*z.values()):
                    continue
            elif gate and not all(endorse(gate, v) for v in z.values()):
                continue
            votes[a] = sum(sum(q) for q in z.values())
        if votes:
            leaves[label] = max(votes, key=lambda a: (votes[a], -a))
    return dict(keys=keys, menu=menu, gate=gate, leaves=leaves)


def route(model, x, base):
    return model["leaves"].get(sig(model["keys"], x), base)


def candidates(rr, values, judges):
    for size in range(3):
        for keys in combinations(values, size):
            block = [None] + [k for k in keys if bank()[k][0] == "pair"]
            for menu in block:
                for gate in judges:
                    yield keys, menu, gate


def search():
    check_old()
    rr = rows()
    values = {}
    judges = []
    for k, (role, f) in bank().items():
        if role == "check":
            if not endorse(k, (1,) * 5) or any(endorse(k, (a,) * 5) for a in (-1, 0)):
                continue
            if not any(ast.dump(bank()[j][1]) == ast.dump(f) for j in judges):
                judges.append(k)
        else:
            vs = tuple(value(k, r["x"]) for r in rr)
            if vs not in values.values():
                values[k] = vs
    scores = []
    domains = sorted({r["domain"] for r in rr})
    for keys, menu, gate in candidates(rr, values, judges + [""]):
        results = {}
        for domain in domains:
            train = [i for i, r in enumerate(rr) if r["domain"] != domain]
            model = fit(rr, values, train, keys, menu, gate)
            z = Counter()
            for i, r in enumerate(rr):
                if r["domain"] != domain:
                    continue
                a = model["leaves"].get(signature(values, i, keys), r["base"])
                z[diff(r["loss"][a], r["loss"][r["base"]])] += 1
            results[domain] = [z[1], z[-1], z[0]]
        rates = [(w - l) / (w + l + t) for w, l, t in results.values()]
        scores.append(
            dict(
                keys=keys,
                menu=menu,
                gate=gate,
                cv=results,
                worst=round(min(rates), 7),
                avg=round(mean(rates), 7),
            )
        )
    scores.sort(
        key=lambda a: (
            -a["avg"],
            -a["worst"],
            len(a["keys"]),
            not a["menu"],
            str(a["keys"]),
            a["gate"],
        )
    )
    policies31 = {}
    for name, pred in {
        "learned": lambda p: p["gate"],
        "no_check": lambda p: not p["gate"],
        "no_menu": lambda p: p["gate"] and not p["menu"],
        "no_split": lambda p: p["gate"] and not p["keys"],
        "menu": lambda p: p["gate"] and p["menu"],
        **{k: lambda p, k=k: p["gate"] == k for k in judges},
    }.items():
        best = next(p for p in scores if pred(p))
        policies31[name] = fit(
            rr, values, range(len(rr)), best["keys"], best["menu"], best["gate"]
        )
        print(name, best, policies31[name]["leaves"], flush=True)
    diagnosis = {}
    for key in values:
        cells = defaultdict(list)
        for r, v in zip(rr, values[key]):
            cells[str(v)].append(r)
        diagnosis[key] = {
            n: {
                t: compare(
                    [r["loss"][2] for r in a if r["world"] == t],
                    [r["loss"][0] for r in a if r["world"] == t],
                )
                for t in ("stable", "shifted")
            }
            for n, a in cells.items()
        }
    put(
        ROOT31 / "learned.json",
        dict(policies=policies31, signals=diagnosis, checks=judges, ranking=scores),
    )


if __name__ == "__main__":
    search()
