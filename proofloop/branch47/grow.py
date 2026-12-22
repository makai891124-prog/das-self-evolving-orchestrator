"""Backward induction, with a streaming contest over observation languages."""

from .fork import *

NAMES = ["constant", "past", "current", "built", "no_code"]


def library(width, name):
    if name == "past":
        return [["id", i, i] for i in range(93)]
    if name == "current":
        return [["id", i, i] for i in range(186)]
    # Drop the last three historic model programs, and the last two new ones.
    cols = [
        i
        for i in range(width)
        if name != "no_code"
        or (i < 279 and i % 93 < 90)
        or (i >= 279 and (i - 279) % 14 < 12)
    ]
    items = [["id", i, i] for i in cols]
    # Combine each observation with its past values, and compare columns
    # across all three observations, including automatically generated ones.
    if width > 279:
        for f, i, j in language(width - 279):
            if f != "id" and i + 279 in cols and j + 279 in cols:
                items.append([f, i + 279, j + 279])
        for i in range(93):
            if i in cols:
                items.extend([[op, i, i + 93] for op in ("plus", "times")])
    return items


def decide(model, sig):
    for key in ("1", "2"):
        if key in sig and choose(model[key], sig[key]):
            return int(key)
    return 0


def fit(rows, name):
    policy = {}
    for key in ("2", "1"):
        group = [r for r in rows if key in r["sig"]]
        X = np.array([r["sig"][key] for r in group])
        W = np.array(list(map(wave, group)))
        Z = []
        for r in group:
            cont = (
                2
                if key == "1" and "2" in r["sig"] and choose(policy["2"], r["sig"]["2"])
                else 0
            )
            Z.append([r["y"][cont], r["y"][int(key)]])
        Z = np.array(Z)
        if name == "constant":
            totals = np.stack([Z[W == w].sum(axis=0) for w in sorted(set(W))])
            rule = [int(np.argmax(score(totals)))]
        else:
            rule = search(Language(X, library(X.shape[1], name)), Z, W)[0]
        policy[key] = rule
    return policy


def grow(folder):
    rows = []
    for item in read(ROOT / "index.json"):
        with gzip.open(folder / (item["name"] + ".gz"), "rt", encoding="utf8") as fp:
            part = json.load(fp)
        assert len(part) == item["n"] and item["sha"] == digest(part)
        rows.extend(part)
    trace = []
    live = {"1": [0], "2": [0]}
    prior = {}
    past = []
    contests = []
    for k in range(4):
        batch = [r for r in rows if wave(r) == k]

        def evaluate(model):
            return [r["y"][decide(model, r["sig"])] for r in batch]

        outcome = evaluate(live)
        failures = [r["idx"] for r, z in zip(batch, outcome) if z < max(r["y"])]
        if prior:
            contests.append([sum(evaluate(prior[name])) for name in NAMES])
        past += batch
        fitted = {name: fit(past, name) for name in NAMES}
        winner = (
            NAMES[int(np.argmax(score(np.array(contests))))] if contests else NAMES[0]
        )
        live = fitted[winner]
        entry = dict(
            models=fitted,
            pre=sum(outcome),
            miss=len(failures),
            examples=failures[:3],
            hold=contests[-1] if contests else [],
            n=len(batch),
            winner=winner,
            model=live,
        )
        trace.append(entry)
        prior = fitted
        print("GROW47", k, entry["pre"], entry["hold"], winner, live, flush=True)
    put(ROOT / "models.json", trace)


if __name__ == "__main__":
    grow(Path(sys.argv[1]))
