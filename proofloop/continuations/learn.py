"""Extract candidate distinctions from the generated programs, then try to falsify them."""

from .challenge import *
from itertools import combinations


@lru_cache(None)
def bank():
    progs = {}
    for result, book, field in [
        ("feedback", "drafts", "observation"),
        ("revisions", "proposals", "results"),
        ("repairs", "retry", "results"),
        ("judgments", "standards", "results"),
    ]:
        raw = read(ROOT / (book + ".json"))
        for k, r in read(ROOT / (result + ".json")).items():
            if "error" not in r[field]:
                progs[k] = (r["role"], decode(raw[k]["text"], r["role"]))
    return progs


@lru_cache(None)
def probes():
    out = {}
    for k, (role, f) in bank().items():
        if role not in ("edit", "signature", "key", "choose"):
            continue
        if role != "edit":
            out[k] = f
        args = [a.arg for a in f.args.args]
        if args != ["X", "Y", "u", "s"]:
            continue
        for n in ast.walk(f):
            if not isinstance(n, ast.Compare) or len(n.ops) != 1:
                continue
            if not {v.id for v in ast.walk(n) if isinstance(v, ast.Name)} <= set(
                args + ["max", "min", "sum", "len", "abs"]
            ):
                continue
            for op in (ast.Eq(), ast.Lt(), ast.Gt()):
                test = ast.unparse(ast.Compare(n.left, [op], n.comparators))
                out[test] = decode("def key(X,Y,u,s): return " + test, "key")
    return out


def observe(x):
    values = {}
    for k, fn in probes().items():
        try:
            values[k] = signature(fn, x)
        except Exception:
            values[k] = None
    return values


def prepare(rows):
    for r in rows:
        if not r["real"]:
            continue
        u, v = observe(r["x"]), observe(r["y"])
        r["features"] = u
        r["same_keys"] = {k for k in u if u[k] is not None and u[k] == v[k]}
        r["same_keys"].update(
            "field" + str(j) for j, (a, b) in enumerate(zip(r["x"], r["y"])) if a == b
        )


def accept(row, rule):
    return all(row["same"][: rule["checks"]]) and row["same_keys"].issuperset(
        rule["keys"]
    )


def audit(rows, rule):
    stats = Counter()
    for r in rows:
        if not r["real"]:
            continue
        a = accept(r, rule)
        truth = all(r["same"])
        checks = rule["checks"]
        stats.update(
            n=1,
            yes=int(a),
            wrong=int(a and not truth),
            miss=int(not a and truth),
            joint_failure=int(a and any(v["incompatible"] for v in r["choices"])),
            switched_failure=int(a and not r["same"][2]),
            pairs_replayed=int(checks > 0) + int(checks > 1 and r["same"][0]),
        )
    return stats


def train(rows):
    rules = []
    universe = sorted(set().union(*(r["same_keys"] for r in rows)))
    useful = [k for k in universe if any(k not in r["same_keys"] for r in rows)]
    for n in range(3):
        for j in range(3):
            for keys in combinations(useful, j):
                rule = dict(keys=list(keys), checks=n)
                a = audit(rows, rule)
                rules.append((a, rule))

    def cost(t):
        a, r = t
        return a["wrong"] + a["miss"], a["pairs_replayed"], len(r["keys"])

    def conservative(t):
        a, r = t
        return a["wrong"], a["miss"], a["pairs_replayed"], len(r["keys"])

    return {
        k: dict(rule=r, dev=a)
        for k, (a, r) in [
            ("balanced", min(rules, key=cost)),
            ("cautious", min(rules, key=conservative)),
            ("unpaid", min((q for q in rules if not q[1]["checks"]), key=cost)),
        ]
    }


def votes(z):
    verdicts = {}
    for k, (role, f) in bank().items():
        if role == "admit":
            try:
                verdicts[k] = accepts(f, z)
            except Exception:
                verdicts[k] = None
        if role == "standard":
            try:
                verdicts[k] = interpret(f, *z[0], *z[1]) is True
            except Exception:
                verdicts[k] = None
    return verdicts


def pick(rule, features, base):
    if rule is None:
        return base
    key = rule["key"]
    if key == "constant":
        return rule["action"]
    v = features.get(key)
    if v is None:
        return base
    if "action" not in rule:
        return v if v in range(4) else base
    return rule["action"] if v == rule["match"] else base


def select(data):
    rows = [r for r in data if r["edit"] == next(iter(drafts()[0]))]
    for r in rows:
        r["base"] = incumbent(r["x"])
        if "features" not in r:
            r["features"] = observe(r["x"])
    contestants = [None] + [dict(key="constant", action=a) for a in range(4)]
    for k in probes():
        values = {r["features"][k] for r in rows}
        if k.startswith("choose"):
            contestants.append(dict(key=k))
        if None not in values and 1 < len(values) <= 4:
            for v, a in product(sorted(values), range(4)):
                contestants.append(dict(key=k, match=v, action=a))
    trials = []
    for rule in contestants:
        z = [Counter(), Counter()]
        for r in rows:
            v = r["outcomes"][0][0]
            j = pick(rule, r["features"], r["base"])
            z[r["regime"]][diff(v[j], v[r["base"]])] += 1
        score = [[c[1], c[-1], c[0]] for c in z]
        trials.append(dict(rule=rule, score=score, votes=votes(score)))

    def priority(trial):
        gain = [w - l for w, l, t in trial["score"]]
        return (sum(v == True for v in trial["votes"].values()), min(gain), sum(gain))

    best = max(trials, key=priority)
    direct = max(
        (r for r in trials if r["rule"] and "action" not in r["rule"]), key=priority
    )
    return dict(selected=best, direct=direct, trials=trials)


def learn(cache):
    data = read(cache / "corrected33.json")
    prepare(data)
    actual = [r for r in data if r["real"]]
    rules = train(actual)
    folds = {}
    for label in ("tag", "edit"):
        for test in sorted({r[label] for r in actual}):
            held = [r for r in actual if r[label] == test]
            fitted = train([r for r in actual if r[label] != test])
            folds[test] = {
                name: dict(rule=t["rule"], unseen=audit(held, t["rule"]))
                for name, t in fitted.items()
            }
    candidate = select(data)
    print(rules, candidate["selected"], flush=True)
    put(
        ROOT / "learning.json",
        dict(probes=list(probes()), rules=rules, folds=folds, policy=candidate),
    )


if __name__ == "__main__":
    learn(Path(sys.argv[1]))
