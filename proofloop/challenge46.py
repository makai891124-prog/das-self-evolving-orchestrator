"""Post-hoc counterexamples and exact reassignment expectations. No policy updates."""

from .review46 import *
from fractions import Fraction
from itertools import combinations


def pick(row, k, w, l):
    first = bound(w, l, k, 1)
    return [value(w, l, k), int(first > 0), int(first < 0), first]


def assign(records, key):
    # Shuffle within tag, batch, design, law and eligibility. Preserve the observed
    # schedule counts exactly. This is a diagnostic, not a deployable baseline.
    groups = defaultdict(list)
    for r in records:
        groups[(r["tag"], r["key"], r["law"], bool(r["root"]))].append(r)
    observed = [0] * 4
    expected = [Fraction(0)] * 4
    mutable = 0
    permitted = 0
    for rs in groups.values():
        clock = Counter(x["codes"][key] for x in rs)
        for r in rs:
            w, l = map(lambda k: int(r[k], 16), ("win", "loss"))
            vals = {k: pick(r, k, w, l) for k in clock}
            mutable += int(len(set(v[0] for v in vals.values())) > 1)
            permitted += int(len(clock) > 1)
            for j in range(4):
                observed[j] += vals[r["codes"][key]][j]
                expected[j] += Fraction(
                    sum(n * vals[k][j] for k, n in clock.items()), len(rs)
                )
    return dict(
        observed=observed,
        expected=[str(f) for f in expected],
        improvement=[round(float(o - e), 4) for o, e in zip(observed, expected)],
        varied=permitted,
        mutable=mutable,
    )


def tree(records, kind):
    # Optimistic bound with full knowledge of labels, before and after excluding source groups.
    cells = defaultdict(list)
    for r in records:
        if not r["root"]:
            continue
        x = r["root"]
        identity = {
            "constant": (),
            "order": (r["law"], *r["r"]),
            "shape": tuple(x[17:23]),
            "both": (r["law"], *r["r"], *x[17:23]),
            "council": tuple(x[90:]),
            "geometry": tuple(x[27:90]),
            "active": tuple(r["triggers"]),
            "all": tuple(x),
        }[kind]
        cells[identity].append(r)
    totals = Counter()
    example = None
    for group in cells.values():
        sums = [sum(r["future"][i] for r in group) for i in range(4)]
        best = max(sums)
        ideal = sum(max(r["future"]) for r in group)
        totals["best"] += best
        totals["ideal"] += ideal
        totals["conflicts"] += int(best < ideal)
        totals["singletons"] += int(len(group) == 1)
        if best < ideal and not example:
            for r, s in combinations(group, 2):
                if not set(r["optimal"]) & set(s["optimal"]):
                    example = [[x["id"], x["future"]] for x in (r, s)]
                    break
        for r in group:
            support = [x for x in group if x["source"] != r["source"]]
            if not support:
                totals["no_peer"] += 1
            score = [sum(q["future"][j] for q in support) for j in range(4)]
            m = score.index(max(score))
            totals["held"] += r["future"][m]
            totals["selected"] += int(m != 0)
    return dict(cells=len(cells), **totals, example=example)


def analyze(records, program):
    witnesses = {}
    for x in records:
        w = int(x["win"], 16)
        l = int(x["loss"], 16)
        x["future"] = [bound(w, l, 256 * m, 1) for m in range(4)]
        x["optimal"] = [m for m, v in enumerate(x["future"]) if v == max(x["future"])]
        x["triggers"] = []
        m = 0
        if x["root"]:
            for i, (t, j, u, s, a) in enumerate(program):
                if t in (None, 0) and int(x["root"][j] > u) == s:
                    x["triggers"].append(i)
                    m = a
        assert m == x["codes"]["shared"] // 256
        for k in (
            "old",
            "no_council",
            "without_model",
            "no_geometry",
            "full",
            "two",
            "reach",
            "ceiling",
        ):
            y = x["delta"][k]
            if y:
                witnesses.setdefault(k + ("+" if y > 0 else "-"), x["id"])
        for j in range(len(program)):
            y = x["delta"][f"drop{j}"]
            if y:
                witnesses.setdefault(str(j) + ("+" if y > 0 else "-"), x["id"])
    return dict(
        n=len(records),
        examples=witnesses,
        partitions={
            k: tree(records, k)
            for k in (
                "constant",
                "order",
                "shape",
                "both",
                "council",
                "geometry",
                "active",
                "all",
            )
        },
        reassigned={
            k: assign(records, k)
            for k in ("shared", "reach", "full", "v45b", "without_model")
        },
    )


def run():
    table, _ = unpack()
    prog = load(Q / "transfer.json")["program"]
    result = {}
    for arm in ARMS:
        for mode in "01":
            records = [
                dict(
                    id=[t, k, x["i"], x["j"]],
                    tag=t,
                    key=k,
                    source=[t, k[0], x["i"]],
                    **x[arm],
                )
                for (t, k), rows in table.items()
                if k[-1] == mode
                for x in rows
            ]
            result[arm + mode] = analyze(records, prog)
    return result


if __name__ == "__main__":
    report = run()
    p = ROOT / "challenge46.json"
    if not p.exists():
        p.write_bytes((json.dumps(report, sort_keys=True, indent=1) + "\n").encode())
    assert load(p) == report
    print("MIX46", report["main0"]["reassigned"]["shared"])
