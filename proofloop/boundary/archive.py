"""Development bank of counterfactual curves. Compute every branch for every prefix."""

import sys, json
from pathlib import Path
from hashlib import sha256
from .ledger import HERE, OLD, read, put
from .induce import programs
from .signals import observe, field, field_choice, compile_signals
from .recover import tapes, curve, load

POWERS = (0, 4, 10)


def build(folder, cache):
    config = programs()
    f = compile_signals(config["sources"])
    result = {}
    for tag in ["r", "p"]:
        rows = read(cache / ("restored-" + tag + ".json"))
        doc = read(OLD / (tag + ".json"))
        for key in doc["order"]:
            data, pin = load(key, folder, doc["pins"][key])
            episodes = []
            for (case, ref), item in zip(
                tapes(*data, len(rows[key]), 6148920 if tag == "r" else 1806100),
                rows[key],
                strict=True,
            ):
                z, y, start, orders, n = case
                prefix = item["prefix"]
                features = observe(f, [z[i] for i in prefix], [y[i] for i in prefix])
                paths = {p: prefix[:] for p in POWERS}
                for order in orders[8:]:
                    memo = {}
                    for power, ids in paths.items():
                        pool = [i for i in order if i not in ids][:n]
                        h = tuple(ids)
                        if h not in memo:
                            memo[h] = field(
                                [z[j] for j in ids],
                                [y[j] for j in ids],
                                [z[j] for j in pool],
                                f,
                            )
                        ids.append(pool[field_choice(memo[h], power)])
                actions = {k: item[k] for k in ["own", "both", "knn"]}
                actions.update(
                    {"field" + str(p): curve(y, ids) for p, ids in paths.items()}
                )
                episodes.append(dict(z=features, actions=actions, prior=item["count"]))
            result[key] = episodes
            print(key, len(episodes), flush=True)
    return result


def summary(data):
    out = {}
    for name, rows in data.items():
        out[name] = {}
        for n in (12, 18):
            selected = [r for r in rows if r["prior"] == n]
            out[name][str(n)] = {
                k: sum(r["actions"][k][2] for r in selected)
                for k in selected[0]["actions"]
            }
    return dict(
        ledger=out, digest=sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()
    )


if __name__ == "__main__":
    cache = Path(sys.argv[2])
    data = build(Path(sys.argv[1]), cache)
    put(cache / "bank.json", data)
    put(HERE / "restored.json", summary(data))
