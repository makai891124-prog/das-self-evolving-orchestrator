"""Second pass: ask for evidence that an extra decision is worth making."""

import json, sys
from pathlib import Path
from itertools import combinations, product
from hashlib import sha256
from .transfer_rate import evolve, read, HERE, parse, run, put


def make_rate():
    docs = evolve()
    vectors = [
        [0] * 6,
        [10] * 6,
        [-3] * 6,
        [1] * 11 + [-80],
        [100] + [-4] * 11,
        [8, 8, 7, 6, 9, -1],
        [4, 4, 4, 4, 0, 0],
    ]
    expected = [0, 1, -1, -1, -1, 1, 1]
    candidates = []
    for j, (n, _, s) in enumerate(docs):
        if n < 0:
            continue
        f = parse(s, "rate")
        for norm in [False, True]:

            def op(g):
                return run(f, g) * 12 // (len(g) if norm else 1)

            if all(op(g) == op(g[::-1]) == op(g * 2) for g in vectors):
                candidates.append((j, norm, [op(g) for g in vectors]))

    def works(v):
        return all((x > 0) - (x < 0) == t for x, t in zip(v, expected))

    for j, n, scores in candidates:
        if works(scores):
            return dict(terms=[[j, n]], join="min")
    for a, b in combinations(candidates, 2):
        for name, combine in [("min", min), ("max", max)]:
            if works([combine(x, y) for x, y in zip(a[2], b[2])]):
                return dict(terms=[list(a[:2]), list(b[:2])], join=name)
    raise ValueError("no score passed")


def scorer(config):
    arc = read(HERE / "rates.json")
    terms = [(parse(arc[str(i)]["text"], "rate"), norm) for i, norm in config["terms"]]
    join = {"min": min, "max": max}[config["join"]]

    def rate(g):
        return join(
            [run(f, g) * 12 // (len(g) if normalize else 1) for f, normalize in terms]
        )

    return rate


def select(data, mode, rate):
    arms = ["own", "field0", "field4", "field10"] + (
        ["knn", "both"] if mode == "on" else []
    )

    def fit(rows):
        def challenge(base, leaf=None):
            def score(a):
                gain = [
                    sum(
                        r["curves"][base][-1] - r["curves"][a][-1]
                        for r in block
                        if leaf is None or r["choices"][mode] == leaf
                    )
                    for block in rows
                ]
                return (rate(gain), sum(gain))

            best = max(arms, key=score)
            return best if score(best)[0] > 0 else base

        base = challenge("own")
        return dict(default=base, leaves={k: challenge(base, k) for k in arms})

    folds = []
    for i, hold in enumerate(data):
        cfg = fit(data[:i] + data[i + 1 :])
        folds.append(
            sum(
                r["curves"][cfg["default"]][-1]
                - r["curves"][cfg["leaves"][r["choices"][mode]]][-1]
                for r in hold
            )
        )
    result = fit(data)
    result.update(folds=folds, conditional=rate(folds) > 0)
    return result


def train(folder):
    cfg = make_rate()
    rate = scorer(cfg)
    data = []
    for key in ("small", "large"):
        path = folder / (key + "-data.json")
        spec = read(HERE / (key + ".json"))
        if sha256(path.read_bytes()).hexdigest() != spec["trace"]:
            raise ValueError("archive mismatch")
        tables = read(path)
        data.extend([tables[n] for n in spec["order"]])
    return dict(
        rate=cfg,
        on=select(data, "on", rate),
        off=select(data, "off", rate),
        continue_allocation=rate(
            [
                v
                for k in ("small", "large")
                for v in read(HERE / (k + ".json"))["tests"]["adaptive-equal"][
                    "domains"
                ]
            ]
        )
        > 0,
    )


if __name__ == "__main__":
    result = train(Path(sys.argv[1]))
    put(HERE / "second.json", result)
    print(result)
