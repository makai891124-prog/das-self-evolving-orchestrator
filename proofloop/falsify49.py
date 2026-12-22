"""Descriptive falsification on public option48 receipts. No router or solver calls."""

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).parent / "option48"
ARMS = ("main", "cut", "bare")
SPECIAL = {"maxflow", "star"}


def load(file):
    return json.loads((ROOT / file).read_bytes())


def stamp(x):
    return sha256(
        json.dumps(x, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def observe(row):
    s, rel, pair = row["s"], row["rel"], row["pair"]
    ids = row["chosen"]
    assert bool(s) == row["reached"]
    if not s:
        status = (
            "early" if row["early"] else ("merged" if row["eligible"] else "inactive")
        )
        assert ids["forceL"] == ids["forceLreverse"]
        return dict(stage=status, val=0)
    assert len(s) == 322 and s[77] == s[50] - s[32] and s[170] == s[143] - s[125]
    assert not row["early"] and row["eligible"]
    for a, i in enumerate((2, 4, 5)):
        for b, j in enumerate((2, 4, 5)):
            assert pair[a][b] == rel[i][j]
    assert all(rel[5][k] == max(rel[1][k], rel[3][k]) for k in range(6))
    assert min(pair[2][0], pair[2][1]) <= 0
    gate = s[77] <= -16
    yes = rel[3][0]
    assert yes in (0, 1) and row["plans"]["forceL"] == (7 if gate else 1)
    # Following L = 1, reserving the final slot for the unbought F = 2.
    act, rev = ids["forceL"], ids["forceLreverse"]
    assert (act, rev) == ((2 - yes, 1 + yes) if gate else (1, 1))
    d = rel[4][5]
    contrast = (2 * yes - 1) * d
    assert pair[act][rev] == gate * contrast
    if d > 0:
        assert rel[4][3] > 0
    if d < 0:
        assert rel[1][0] > 0
    return dict(
        stage="gate" if gate else "fixed",
        val=pair[act][rev],
        yes=yes,
        d=d,
        contrast=contrast,
        vsFF=pair[act][0],
        vsLF=pair[act][1],
        vsFL=pair[act][2],
        excluded=int(min(pair[0][1], pair[0][2]) > 0),
        s=s,
    )


def collect():
    groups = [entry for block in load("remote.json").values() for entry in block]
    assert len(groups) == len({(tag, key) for tag, key, _ in groups}) == 100
    data = {}
    for tag, key, digest in sorted(groups):
        assert tag.isalpha() and key[0] in "01"
        rows = load(f"{tag}{key[0]}.json")[key]
        assert len(rows) == 12 and stamp(rows) == digest
        for pos, row in enumerate(rows):
            i, j = divmod(pos, 4)
            assert (i, j) == (row["i"], row["j"])
            idx = (tag, key, i, j)
            data[idx] = {a: observe(row[a]) for a in ARMS}
    assert len(data) == 1200
    return data, stamp(sorted(groups))


def wlt(xs):
    c = Counter(xs)
    return [c[v] for v in (1, -1, 0)]


def source(idx):
    tag, key, i, j = idx
    return tag, key[0], i


def target(idx):
    return (*source(idx), idx[3])


def stage(rows):
    return Counter(r["stage"] for _, r in rows)


def active(rows):
    return [(k, r) for k, r in rows if r["stage"] == "gate"]


def stat(rows, key="val"):
    return wlt(r[key] for _, r in rows)


def origins(rows, group):
    bucket = defaultdict(list)
    for k, r in rows:
        bucket[group(k)].append(r["val"])
    return dict(
        groups=len(bucket),
        positive=sum(1 in z for z in bucket.values()),
        negative=sum(-1 in z for z in bucket.values()),
        mixed=sum(min(z) < 0 < max(z) for z in bucket.values()),
        net_sign=wlt((sum(z) > 0) - (sum(z) < 0) for z in bucket.values()),
    )


def permute(rows, strata):
    # Diagnostic only. Fix per-block number of improvements and all LF vs FL margins.
    # This is a hypothetical reassignment, not an intervention in the solver.
    bins = defaultdict(list)
    for k, r in rows:
        bins[strata(k)].append(r)
    poly = Counter({0: 1})
    variable = 0
    for block in bins.values():
        m = sum(r["yes"] for r in block)
        n = len(block)
        outcomes = Counter(
            sum((1 if i in a else -1) * r["d"] for i, r in enumerate(block))
            for a in combinations(range(n), m)
        )
        assert sum(outcomes.values()) == comb(n, m)
        variable += len(outcomes) > 1
        new = Counter()
        for j, u in poly.items():
            for k, v in outcomes.items():
                new[j + k] += u * v
        poly = new
    obs = sum(r["val"] for _, r in rows)
    assert obs in poly
    count = sum(poly.values())
    return dict(
        groups=len(bins),
        variable=variable,
        net=obs,
        support=[min(poly), max(poly)],
        configurations=count,
        expected=str(Fraction(sum(k * v for k, v in poly.items()), count)),
        upper_mass=str(Fraction(sum(v for k, v in poly.items() if k >= obs), count)),
    )


def profile(rows):
    yes = active(rows)
    fixed = [x for x in rows if x[1]["stage"] == "fixed"]
    return dict(
        stage=stage(rows),
        total=stat(rows),
        gate=stat(yes),
        by_improvement={
            str(q): stat([x for x in yes if x[1]["yes"] == q]) for q in (0, 1)
        },
        vsFF=stat(yes, "vsFF"),
        vsLF=stat(yes, "vsLF"),
        vsFL=stat(yes, "vsFL"),
        both_lose_to_FF=sum(r["excluded"] for k, r in yes),
        reverse_win_but_not_vsFF=Counter(
            str(r["vsFF"]) for k, r in yes if r["val"] > 0 and r["vsFF"] <= 0
        ),
        reverse_wins_vsFF=stat([x for x in yes if x[1]["val"] > 0], "vsFF"),
        proxy_at_minus16={
            j: stat([x for x in yes if brief(x[1])[j] <= -16])
            for j in ("read49", "gate52", "read52")
        },
        fixed_if_enabled=stat(fixed, "contrast"),
        targets=origins(yes, target),
        sources=origins(yes, source),
        permute_same_source_start=permute(yes, lambda k: (*source(k), k[1][2])),
        outside=stat([x for x in yes if x[0][0] not in SPECIAL]),
    )


def paired(rows, other):
    match = []
    tab = defaultdict(list)
    for k, r in rows:
        z = other[k]
        tab[(r["stage"], z["stage"])].append((r["val"], z["val"]))
        if r["stage"] == z["stage"] == "gate":
            match.append(
                dict(
                    idx=list(k),
                    left=brief(r),
                    right=brief(z),
                    changed_columns=sum(a != b for a, b in zip(r["s"], z["s"])),
                )
            )
    return dict(
        intersection=match,
        by_stage={
            a
            + "_"
            + b: dict(n=len(t), left=wlt(v for v, w in t), right=wlt(w for v, w in t))
            for (a, b), t in tab.items()
        },
    )


def brief(r):
    return {k: r[k] for k in ("val", "vsFF", "yes", "d", "excluded")} | dict(
        gate49=r["s"][77],
        read49=r["s"][41] - r["s"][32],
        gate52=r["s"][170],
        read52=r["s"][134] - r["s"][125],
    )


def mine(panels):
    # No executable rules are created. Enumerate signed columns of the paid prefix,
    # keeping every implication with two distinct positive source groups in batch 0.
    # The consequent is strict advantage over reversed feedback, ties count as failures.
    pool = {k: active(v) for k, v in panels.items()}
    first = pool["batch0"]
    aliases = defaultdict(list)
    checks = Counter()
    for j in range(322):
        for sign in (-1, 0, 1):

            def holds(r):
                x = r["s"][j]
                return (x > 0) - (x < 0) == sign

            selection = tuple(i for i, (k, r) in enumerate(first) if holds(r))
            if len({source(first[i][0]) for i in selection}) < 2:
                continue
            checks["supported"] += 1
            if not all(first[i][1]["val"] == 1 for i in selection):
                continue
            checks["perfect"] += 1
            audit = {}
            for name, rows in pool.items():
                subset = [(k, r) for k, r in rows if holds(r)]
                fails = [k for k, r in subset if r["val"] != 1]
                losses = [k for k, r in subset if r["val"] < 0]
                checks[
                    name + ("_failed" if fails else "_empty" if not subset else "_held")
                ] += 1
                audit[name] = dict(
                    wlt=stat(subset),
                    witness=list(fails[0]) if fails else None,
                    loss=list(losses[0]) if losses else None,
                )
            aliases[selection].append(dict(column=j, sign=sign, test=audit))
    return dict(
        total=322 * 3,
        checks=checks,
        distinct_masks=len(aliases),
        implications=[
            dict(development=[list(first[i][0]) for i in indices], aliases=items)
            for indices, items in aliases.items()
        ],
    )


def run():
    data, hashes = collect()
    native = {a: [(k, v[a]) for k, v in data.items() if k[1][-1] == "0"] for a in ARMS}
    main = native["main"]
    fired = active(main)
    batches = {"batch" + b: [x for x in main if x[0][1][0] == b] for b in "01"}
    starts = {"start" + b: [x for x in main if x[0][1][2] == b] for b in "01"}
    panels = {
        **native,
        **batches,
        **starts,
        "mirror": [(k, v["main"]) for k, v in data.items() if k[1][-1] == "1"],
        "other_domains": [x for x in main if x[0][0] not in SPECIAL],
    }
    tags = sorted({k[0] for k, r in main})
    profiles = {a: profile(rows) for a, rows in panels.items()}
    overlap = {a: paired(main, dict(native[a])) for a in ("cut", "bare")}
    overlap["start"] = paired(
        starts["start0"],
        {(t, k.replace("_1_", "_0_"), i, j): r for (t, k, i, j), r in starts["start1"]},
    )
    drops = []
    for pair in combinations(tags, 2):
        counts = stat([x for x in fired if x[0][0] not in pair])
        drops.append(dict(omit=list(pair), remaining=counts, net=counts[0] - counts[1]))
    drops.sort(key=lambda a: a["net"])
    assert len(main) == 624 and len(fired) == 35 and len(active(native["cut"])) == 39
    assert len(overlap["cut"]["intersection"]) == 7
    assert stat(fired) == [10, 3, 22] and profiles["main"]["outside"][:2] == [2, 3]
    return dict(
        public_manifest=hashes,
        profiles=profiles,
        overlap=overlap,
        by_domain={t: stat([x for x in fired if x[0][0] == t]) for t in tags},
        omit_two=drops,
        conditions=mine(panels),
        gate_receipts=[dict(idx=list(k), **brief(r)) for k, r in fired],
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions")
    record = run()
    output = Path(__file__).with_suffix(".json")
    encoded = (json.dumps(record, sort_keys=True, indent=1) + "\n").encode()
    if output.exists():
        assert output.read_bytes().replace(b"\r\n", b"\n") == encoded
    else:
        output.write_bytes(encoded)
    print(
        json.dumps(
            dict(main=record["profiles"]["main"], checks=record["conditions"]["checks"])
        )
    )
