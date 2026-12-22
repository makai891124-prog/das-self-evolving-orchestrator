"""Exploratory objections after the seal. Keep these separate from eligibility."""

from .review41 import review41, LAB, ROOT, count, load, net
from collections import Counter
import json


def obstruction(sets):
    """Return an inclusion-minimal certificate that no single commitment works."""

    def allowed(keys):
        return set.intersection(*(sets[k] for k in keys))

    keys = [k for k, s in enumerate(sets) if s]
    if not keys or allowed(keys):
        return []
    for k in list(keys):
        sub = [j for j in keys if j != k]
        if sub and not allowed(sub):
            keys = sub
    assert not allowed(keys) and all(allowed([j for j in keys if j != k]) for k in keys)
    return keys


def conflicts():
    from itertools import combinations

    evidence = []
    tally = Counter()
    groups = {}
    for x, r in zip(
        load(LAB / "losses.json"), load(LAB / "resolution.json"), strict=True
    ):
        assert x["idx"] == r["idx"]
        vectors = [x["result"]] + x["tapes"]
        masks = [{i for i, v in enumerate(row) if v > 0} for row in vectors]
        good = [s for s in masks if s]
        core = obstruction(masks)
        # Minimum number of distinct words sufficient IF the tape identified the winning subset.
        width = next(
            n
            for n in range(len(vectors) + 1)
            if any(
                all(set(z) & s for s in good)
                for z in combinations(range(len(vectors[0])), n)
            )
        )
        assert (width > 1) == bool(core)
        label = (
            "all_empty" if not good else ("core" + str(len(core)) if core else "common")
        )
        tally[label] += 1
        g = groups.setdefault(str(x["upper"]), Counter())
        g[label] += 1
        choices = [q["choice"] for q in r["probes"]]
        blind = max(sum(k in s for s in masks) for k in range(len(vectors[0])))
        g["missing"] += len(masks) - len(good)
        g["forced_miss"] += len(good) - blind
        g["adaptive_beyond_empty"] += sum(
            not s and v > 0 for s, v in zip(masks, choices)
        )
        g["adaptive_any_win"] += int(1 in choices)
        if not good:
            g["rescued_history"] += int(1 in choices)
        evidence.append(
            dict(
                idx=x["idx"],
                winners=[sorted(s) for s in masks],
                core=core,
                width=width,
                best_blind=blind,
                choice=choices,
            )
        )
    return dict(groups=groups, tally=tally, examples=evidence)


def stress(data):
    table = {}
    for mode in ("native", "mirror"):
        d = data[mode]
        names = list(d["domains"])
        rows = {t: load(LAB / f"{t}0.json") | load(LAB / f"{t}1.json") for t in names}
        objections = {}
        for m, original in dict(
            d["all"]["paired"], withdraw=d["all"]["withdraw"]
        ).items():

            def score(t, k):
                return [
                    r["withdraw"] if m == "withdraw" else r["delta"][m]
                    for r in rows[t][k]
                ]

            totals = {t: {k: score(t, k) for k in d["blocks"]} for t in names}
            assert (
                count(s for v in totals.values() for a in v.values() for s in a)
                == original
            )
            omitted = {}
            for omit in names:
                blocks = [
                    count(s for t in names if t != omit for s in totals[t][k])
                    for k in d["blocks"]
                ]
                result = list(map(sum, zip(*blocks)))
                omitted[omit] = dict(outcome=result, net=[net(y) for y in blocks])
            objections[m] = dict(
                original=original,
                omit=omitted,
                flips=[
                    t
                    for t, x in omitted.items()
                    if net(original) * net(x["outcome"]) < 0
                ],
            )
        table[mode] = objections
    return table


def observation():
    from .scope41.blind import (
        Controller,
        fresh,
        play,
        policies,
        base,
        fixed,
        Tape,
        choices41,
        sense,
        view,
        extend,
        diff,
        target41,
    )

    # Replace the forest by the sole rank forecast identified by the training attack.
    # Compare the two policies on their own histories, with identical random tapes.
    assert target41() == 3

    def rank_only(a, t, opts):
        good = choices41(tape, a, t, opts)
        if not good:
            return tape.default
        X = sense(a, opts, good, t)
        return good[min(range(len(X)), key=lambda i: X[i][3])]

    f = policies()[0]
    examples = {}
    test = review41()
    domains = {}
    for side, name in enumerate(("native", "mirror")):
        all_cases = {}
        for tag in test[name]["domains"]:
            trials = []
            for b in range(2):
                batch = load(LAB / f"{tag}{b}.json")
                for off in range(2):
                    k = f"{b}_{off}_{side}"
                    for i, task, s in fresh(tag, b, bool(off), bool(side)):
                        p = play(f, task(0, 0), None, 0, False)[0]
                        for j in range(4):
                            r = batch[k][4 * i + j]
                            trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                            start = base(f, p, trip, fixed())[1]
                            tape = Tape(trip[0], start, s + 800 + j)
                            hist, steps = Controller(tape).solve("selected")
                            assert [x[0] for x in steps] == r["moves"]
                            assert sum(x[1] for x in steps) == r["fallback"]
                            y = view(hist)
                            single = view(tape.paid(rank_only)[0])
                            trials.append(diff(y, single))
                            for typ in ("extension", "overruled", "miss"):
                                label = f"{typ}_{tag}_{name}"
                                if test["examples"].get(label) != [tag, k, i, j]:
                                    continue
                                scores = [
                                    view(tape.paid(h, check=True)[0]) for h in range(7)
                                ]
                                local = view(
                                    extend(trip[0], start, "near", tape.seed)[0]
                                )
                                assert diff(min(scores), local) == r["upper"]
                                assert diff(y, local) == r["recover"]
                                assert diff(y, min(scores)) == r["delta"]["best"]
                                assert (
                                    diff(y, scores[r["moves"][0]])
                                    == r["delta"]["commit"]
                                )

                                def short(v):
                                    return float(f"{v:.8g}")

                                examples[label] = dict(
                                    case=[tag, k, i, j],
                                    local=short(local),
                                    fixed=list(map(short, scores)),
                                    selected=short(y),
                                    rank=short(single),
                                    steps=r["moves"],
                                    fallback=r["fallback"],
                                    improve=[
                                        t for t, step in enumerate(steps) if step[2]
                                    ],
                                )
            print(name, tag, count(trials), flush=True)
            all_cases[tag] = trials
        domains[name] = dict(
            by_domain={k: count(v) for k, v in all_cases.items()},
            all=count(y for a in all_cases.values() for y in a),
            without={
                k: count(y for t, a in all_cases.items() if t != k for y in a)
                for k in all_cases
            },
            paired=all_cases,
        )
    assert set(test["examples"]) == set(examples)
    return dict(omission=stress(test), traces=examples, forecast=domains)


if __name__ == "__main__":
    limits = conflicts()
    cert = ROOT / "limits41.json"
    if not cert.exists():
        cert.write_text(json.dumps(limits, indent=1) + "\n", encoding="utf8")
    assert limits == load(cert)
    result = observation()
    path = ROOT / "challenge41.json"
    if not path.exists():
        path.write_text(json.dumps(result, indent=1) + "\n", encoding="utf8")
    assert result == load(path)
    for tag in ("native", "mirror"):
        print(tag, result["omission"][tag]["simple"], result["forecast"][tag]["all"])
