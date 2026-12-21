"""Development only. Chronological proposal admission followed by paired, priced replay."""

import ast, hashlib, inspect, json, sys
from pathlib import Path
from .lab import HERE, replay, g
from .core import choose, scale, point
from ..summit.program import parse, run

FEE = 100
CAP = 18
MODES = ("equal", "fit", "spread", "vote")
CHECKS = range(4, CAP)
DATASETS = (
    "airfoil",
    "yacht",
    "hardware",
    "wine",
    "power",
    "energy",
    "concrete",
    "estate",
)


def archive():
    return json.loads((HERE / "proposals.json").read_bytes())


def model(id):
    return parse(archive()[id]["text"], id.split(".")[0])


def admit():
    report = replay()
    choices = {}
    for i, (src, v) in enumerate(report["worth"]):
        if isinstance(v, list) and v[:6] == [False, False, True, False, False, False]:
            choices["worth"] = "worth." + str(i)
            break
    for i, (src, v) in enumerate(report["price"]):
        if v == [sum(g), -5, 48, -16, 0, -14, 4]:
            choices["price"] = "price." + str(i)
            break
    a, i = min(
        (v[1], i) for i, (_, v) in enumerate(report["point"]) if isinstance(v, tuple)
    )
    choices.update(point="point." + str(i), error=a)
    if ast.dump(parse(inspect.getsource(point), "point")) != ast.dump(
        model(choices["point"])
    ):
        raise ValueError("generated predictor changed. No audited specialization.")
    return choices


def charge(f, gains, costs):
    if len(gains) != len(costs) or not gains or any(x < 0 for x in costs):
        raise ValueError("unpaired")
    # The selected price is additive. Check against an independent integer account.
    result = sum(
        run(f, gains[i : i + 128], costs[i : i + 128])
        for i in range(0, len(gains), 128)
    )
    if result != sum(gains) - sum(costs):
        raise ValueError("ledger mismatch")
    return result


def regret(y, ids):
    return round(100000 * (min(y[i] for i in ids) - min(y)) / (max(y) - min(y)))


def devroll(case, mode):
    z, y, ids, orders, n = case
    ids = ids[:]
    val = []
    scores = []
    for order in orders:
        candidates = [j for j in order if j not in ids][:n]
        loss = scale([y[j] for j in ids])
        val.append(loss)
        scores.append(regret(y, ids))
        a = choose(mode, [z[j] for j in ids], loss, [z[j] for j in candidates])
        ids.append(candidates[a])
    return val, scores + [regret(y, ids)]


def learn_rule(rows, price, fee=FEE):
    # Evaluate every prefix from the same continuation. At a stop all later labels
    # are removed, and all later improvements are forfeited.
    specs = [dict(cap=n) for n in range(4, CAP + 1)]
    programs = {}
    rejected = []
    for key, obj in archive().items():
        if not key.startswith("need."):
            continue
        try:
            fn = parse(obj["text"], "need")
            name = ast.dump(fn)
            if name in programs:
                continue
            signals = [[run(fn, y) for y in seq] for seq, _ in rows]
            if any(type(v) != int or v < 0 for s in signals for v in s):
                raise ValueError()
            programs[name] = key, signals
        except (
            TypeError,
            ValueError,
            KeyError,
            IndexError,
            ZeroDivisionError,
            SyntaxError,
            RuntimeError,
        ):
            rejected.append(key)
    signals_by_id = dict(programs.values())
    for key, signals in programs.values():
        values = sorted(v for s in signals for v in s)
        cuts = sorted(set(values[len(values) * i // 10] for i in range(1, 10)))
        for cut in cuts:
            for start in [4, 8, 12, 15]:
                for d in [1, -1]:
                    specs.append(
                        dict(key=key, cap=CAP, cut=d * cut, direction=d, start=start)
                    )

    def utility(spec):
        gains = []
        costs = []
        for i, (_, scores) in enumerate(rows):
            n = spec["cap"]
            if "key" in spec:
                s = signals_by_id[spec["key"]][i]
                n = next(
                    (
                        j
                        for j in range(spec["start"], CAP)
                        if s[j - 4] * spec["direction"] <= spec["cut"]
                    ),
                    CAP,
                )
            gains.append(scores[0] - scores[n - 4])
            costs.append((n - 4) * fee)
        return charge(price, gains, costs)

    values = [utility(s) for s in specs]
    j = max(range(15), key=values.__getitem__)
    i = max(range(len(specs)), key=values.__getitem__)
    best = specs[i]
    if "key" in best:
        best["source"] = archive()[best["key"]]["text"]
    return dict(
        stop=best,
        fixed=specs[j]["cap"],
        gain=values[i],
        fixed_gain=values[j],
        candidates=len(specs),
        invalid=rejected,
    )


def fit(folder):
    from ..probe.external import DATA, read
    from ..probe.arena import get, scenario
    from ..reobserve.external import sheet, load

    selected = admit()
    price = model(selected["price"])
    runs = {mode: [] for mode in MODES}
    rounds = []
    for a, key in enumerate(DATASETS):
        loader, pins = (read, get("blind")) if key in DATA else (sheet, load("blind"))
        (X, y), _ = loader(key, folder, pins["pins"][key])
        z = scenario((X, y), 0, CAP, 8)[0].tolist()
        for seed in range(32):
            _, target, ids, orders, n = scenario(
                (X, y * (-1 if seed % 2 else 1)), 701502 + seed, CAP, 8
            )
            case = z, target.tolist(), ids, orders, n
            for k in runs:
                runs[k].append(devroll(case, k))
        if a % 2:
            values = {
                k: charge(
                    price,
                    [v[0] - v[-1] for _, v in rows],
                    [FEE * (CAP - 4)] * len(rows),
                )
                for k, rows in runs.items()
            }
            mode = max(values, key=values.get)
            rule = learn_rule(runs[mode], price)
            result = dict(domains=a + 1, mode=mode, values=values, **rule)
            rounds.append(result)
            print(
                a + 1,
                mode,
                rule["stop"].get("key"),
                rule["fixed"],
                rule["gain"] - rule["fixed_gain"],
                flush=True,
            )
    secondary = learn_rule(runs[mode], price, 500)
    return dict(
        selected=selected,
        fee=FEE,
        rounds=rounds,
        high_fee=dict(fee=500, mode=mode, **secondary),
    )


def record(name, doc):
    p = HERE / (name + ".json")
    if p.exists():
        if json.loads(p.read_bytes()) != doc:
            raise ValueError(name + " mismatch")
        print(name, "verified")
    else:
        with p.open("x", encoding="utf8", newline="\n") as f:
            json.dump(doc, f, indent=2)
            f.write("\n")


if __name__ == "__main__":
    record("policy", fit(Path(sys.argv[1])))
