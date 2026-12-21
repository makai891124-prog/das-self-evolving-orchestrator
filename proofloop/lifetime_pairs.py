"""A second seal. Cross the prior goal with the current goal with time and query designs held fixed."""

from .lifetimes.blind import *
from .lifetimes.temporal import *

PAIRS = HOME / "pairs"
MORE = {
    "MASS": dict(cpus=209, fgl=214, biopsy=699, Boston=506),
    "carData": dict(DavisThin=191, Florida=67, Migration=90, MplsDemo=84),
}


def keyset():
    if freeze30() != read(HOME / "freeze.json"):
        raise ValueError("first test changed")
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in [Path(__file__)]
        + [
            (HOME if q != "relearned" else PAIRS) / (q + ".json")
            for q in ("bits", "bbob", "tables", "freeze", "relearned")
        ]
    }


def occurrences(critics, X, Y, m):
    # Apply each learned test to each cyclic time shift. Keep the archived
    # record in the role that the selected first gate used.
    ret = {}
    for name, judge in critics.items():
        v = []
        for k in range(14):
            v.append(
                int(interpret(judge, X[k:] + X[:k] + [m[0]], Y[k:] + Y[:k] + [m[1]]))
            )
        ret[name] = sum(v)
    return ret


def evidence(f, r, prior, critics):
    cold = execute30(f, r)
    score = occurrences(critics, cold["X"][:14], cold["Y"][:14], prior)
    pay = recheck(f, r, prior[0])
    return score, cold, pay


def select(dataset):
    possible = []
    for k in sorted(dataset[0][2]):
        for cut in range(16):
            for reverse in [False, True]:
                d = Counter()
                for tag, changed, v, adv in dataset:
                    if (v[k] < cut) != reverse:
                        d[tag, changed] += adv
                rates = [
                    d[tag, z] / sum(t == tag and c == z for t, c, w, g in dataset)
                    for tag in ["bits", "bbob", "tables"]
                    for z in (False, True)
                ]
                possible.append(
                    dict(
                        test=k,
                        cut=cut,
                        reverse=reverse,
                        worst=round(min(rates), 7),
                        macro=round(mean(rates), 7),
                        net=sum(d.values()),
                    )
                )
    return sorted(
        possible,
        key=lambda a: (
            -a["worst"],
            -a["macro"],
            -a["net"],
            a["test"],
            a["cut"],
            a["reverse"],
        ),
    )


def learn_again(cache):
    data = read(HOME / "policy.json")
    f = policies()[0]
    xy = tables(cache, FRESH30, read(HOME / "tables.json")["sources"])[1]
    signals = tests()
    dataset = []
    for tag in ("tables", "bits", "bbob"):
        previous = read(HOME / (tag + ".json"))
        for off in [False, True]:
            history = {}
            recorded = Counter()
            for day in range(6):
                for r in series(tag, xy, off, day):
                    u = history.get(r[1])
                    if day:
                        scores, cold, checked = evidence(f, r, u, signals)
                        dataset.append(
                            (
                                tag,
                                day in (3, 5),
                                scores,
                                diff(checked["loss"], cold["loss"]),
                            )
                        )
                    step = roll(f, r, u, data["selected"])
                    history[r[1]] = step["memory"]
                    if day:
                        recorded[diff(step["loss"], cold["loss"])] += 1
            if [recorded[1], recorded[-1]] != previous[str(off)]["temporal"]["total"][
                "new_vs"
            ]["cold"]:
                raise ValueError("drift")
    choices = select(dataset)
    print(choices[:2], len(dataset))
    put(
        PAIRS / "relearned.json",
        dict(rows=len(dataset), hypotheses=choices, selected=choices[0]),
    )
    put(PAIRS / "next_lock.json", keyset())


def blocks(tag, xy, off):
    if tag == "tables":
        for i, (name, v) in enumerate(xy.items()):
            d = v[0].shape[1]
            for a in (1, -1):
                seed = 3140000 + i * 40 + a * 2
                yield name, [
                    ("tables", name, off, Table(v, z), choices(d, s, off), False)
                    for z, s in [(a, seed), (a, seed + 1), (-a, seed + 1)]
                ]
    else:
        ids, cls, d, j = (
            (FIDS, Bits, 64, 36) if tag == "bits" else (range(1, 25), Black, 7, 46)
        )
        for i, a in product(ids, [0, 1]):
            seed = 3150000 + i * 40 + a * 2
            yield str(i), [
                (tag, str(i), off, cls(i, d, j + b), choices(d, s, off), False)
                for b, s in [(a, seed), (a, seed + 1), (1 - a, seed + 1)]
            ]


def matched(tag, xy, off):
    f, _, _, _ = policies()
    critics = tests()
    trained = read(PAIRS / "relearned.json")["selected"]
    old = read(HOME / "policy.json")["selected"]
    collected = defaultdict(list)
    toggles = Counter()
    for k, block in blocks(tag, xy, off):
        prior = execute30(f, block[0])["memory"]
        decisions = []
        for which, r in zip(["stable", "shifted"], block[1:]):
            counts, cold, pay = evidence(f, r, prior, critics)
            spend = (counts[trained["test"]] < trained["cut"]) != trained["reverse"]
            v = roll(f, r, prior, ["", 2 if spend else 0, 2 if spend else 0])
            if v["path"] != (pay if spend else cold)["path"]:
                raise ValueError("noncausal")
            previous = roll(f, r, prior, old)
            warm = execute30(f, r, prior)
            s = dict(
                learned=v["loss"],
                original_rule=previous["loss"],
                pay=pay["loss"],
                cold=cold["loss"],
                warm=warm["loss"],
            )
            for t in ["original", "near", "far", "equal", "chosen"]:
                s[t] = solve(t, r[3], False, off, r[4])[0]
            collected[which].append(s)
            decisions.append((diff(pay["loss"], cold["loss"]), spend))
            toggles[which + "_paid"] += int(spend)
        (a, h), (b, g) = decisions
        toggles["pairs"] += 1
        toggles["choice_change"] += int(h != g)
        toggles["positive_to_negative"] += int(a > 0 > b)
        toggles["negative_to_positive"] += int(a < 0 < b)
    out = dict(decisions=toggles)
    for key, V in collected.items():
        out[key] = meanrow(V)
        out[key]["comparisons"] = {}
        for a in ("original_rule", "pay", "warm"):
            tally = Counter(diff(v[a], v["cold"]) for v in V)
            out[key]["comparisons"][a] = [tally[1], tally[-1]]
    return out


def second(cache):
    if read(PAIRS / "next_lock.json") != keyset():
        raise ValueError("unsealed follow-up")
    dest = PAIRS / "paired.json"
    out = {}
    for tag in ["bits", "bbob", "tables"]:
        xy = {}
        if tag == "tables":
            out["sources"], xy = tables(
                cache, MORE, read(dest)["sources"] if dest.exists() else {}
            )
        for off in (False, True):
            r = matched(tag, xy, off)
            out[tag + "_" + str(off)] = r
            print(
                tag,
                off,
                r["decisions"],
                r["stable"]["new_vs"]["cold"],
                r["shifted"]["new_vs"]["cold"],
                flush=True,
            )
    put(dest, out)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        learn_again(Path(sys.argv[2]))
    elif sys.argv[1] == "test":
        second(Path(sys.argv[2]))
    else:
        raise ValueError("unknown")
