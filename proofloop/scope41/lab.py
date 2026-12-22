"""The model can suggest transformations of live candidate features and counterfactual pairings."""

from .data import *
from .ask import facts


@lru_cache(None)
def value41(src, x):
    v = interpret(decode(src, "value"), list(x))
    if type(v) != int or abs(v) > 10**8:
        raise ValueError("bounded integer required")
    return v


@lru_cache(None)
def perm41(src, n, t):
    p = interpret(decode(src, "shuffle"), n, t)
    if type(p) != list or any(type(v) != int for v in p) or sorted(p) != list(range(n)):
        raise ValueError("not a permutation")
    return p


def logs(folder, j):
    z = read(folder / f"lessons{j}.json")
    assert digest(z) == read(HOME41 / "meter.json")[j]["digest"]
    return z


def experiment(folder, live):
    notes = read(HOME41 / "advice.json")
    dev = [row for case in logs(folder, 0) for row in case["rows"]][::11]
    bank = {} if live else read(HOME41 / "sources.json")
    results = {}
    for j in range(6):
        for kind in ["value", "shuffle"]:
            flag = kind + str(j)
            previous = [
                (bank[k]["text"][:145], v)
                for k, v in results.items()
                if k.startswith(kind)
            ][-2:]
            prompt = (
                facts()
                + " "
                + notes["critic1" if kind == "value" else "critic2"]["answer"][:160]
            )
            if kind == "value":
                msg = "Write def value(x): produce ONE integer desirability score for one candidate edit (higher preferred). x is an integer list. x[0] projection of best quartile of past displacements onto proposed edit; x[1] worst quartile projection, x[2] recent projection, x[3] predicted extra loss by regularized regression (lower better), x[4] length, x[5] signed sum of changes, x[6] number of coordinates changed, x[7] novelty distance, x[8] direction sign, x[9]=x[0]-x[1]. Fields scaled by 100. x[10] time, x[11] binary flag (0 or 1). Seek more wins than losses versus first eligible candidate. Simple integer formula under 3 lines, no large products."
            else:
                msg = "Invent def shuffle(n,t): return a permutation LIST of indices 0 through n-1 given candidate count n=2..7, step t>=0. Try to break correspondence between options and evidence for a counterfactual experiment without changing available actions or costs. Maximize number of wrong pairings while varying over t. Use no scores."
            message = (
                prompt
                + " "
                + msg
                + " Earlier measured attempts: "
                + json.dumps(previous, sort_keys=True)
                + ". Use only list comprehension, if, t or x per signature, integers, range len, + - * // %, min max abs. Return code only."
            )
            raw = request(
                LIVE41 if live else None,
                bank,
                flag,
                message,
                551344 + j * 13 + len(results),
                128,
                0.2 + 0.09 * j,
            )
            try:
                src = ast.unparse(decode(raw, kind))
                if kind == "value":
                    totals = Counter()
                    for X, Y in dev:
                        q = [value41(src, tuple(x)) for x in X]
                        k = max(range(len(q)), key=q.__getitem__)
                        totals.update(
                            wins=int(Y[k] > Y[0]),
                            losses=int(Y[k] < Y[0]),
                            changed=int(k != 0),
                        )
                    result = dict(totals)
                else:
                    ps = [perm41(src, n, t) for n in range(2, 8) for t in range(54)]
                    result = dict(
                        mismatches=sum(i != w for p in ps for i, w in enumerate(p)),
                        distinct=len(set(map(tuple, ps))),
                    )
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:56])
            results[flag] = result
            print(flag, raw[:100], result, flush=True)
    ok = [k for k, v in results.items() if "error" not in v]

    def top(k):
        v = results[k]
        return v["wins"] - v["losses"]

    values = sorted([k for k in ok if k.startswith("value")], key=top, reverse=True)
    tests = [k for k in ok if k.startswith("shuffle")]
    key = max(tests, key=lambda k: (results[k]["mismatches"], results[k]["distinct"]))

    def normalize(k, kind):
        return ast.unparse(decode(bank[k]["text"], kind))

    lib = dict(
        scores=list(dict.fromkeys(normalize(k, "value") for k in values))[:3],
        control=normalize(key, "shuffle"),
    )
    print(lib, flush=True)
    put(HOME41 / "sources.json", bank)
    put(HOME41 / "feedback.json", results)
    put(HOME41 / "lib.json", lib)


if __name__ == "__main__":
    experiment(Path(sys.argv[1]), len(sys.argv) > 2)
