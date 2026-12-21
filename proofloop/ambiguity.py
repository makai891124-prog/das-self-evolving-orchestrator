"""Post-hoc finite information bound. Search for counterexamples under order changes.
A decision made before the new stream has no access to its starting point.
"""

from .decision.blind import (
    CONTEXT,
    HERE,
    LATER,
    extra,
    outcomes,
    read,
    routes,
    truth,
    run_one,
    put,
    e,
)
from pathlib import Path
import sys


def recover(cache, doc):
    groups = [{}, {}]
    for name, meta in doc["sources"].items():
        rows = read(cache / (name + ".json"))["rows"]
        local = [[a, b, {j: w[j] for j in e.LOCAL}] for a, b, w in rows]
        for group, part, field in zip(groups, (rows, local), ("trace", "isolated")):
            if e.hash_of(part) != meta[field]:
                raise ValueError("trace drift")
            group[name] = dict(rows=part, telemetry=doc["telemetry"][name])
    return routes(groups)


def regret_floor(deltas):
    # Sum over rotations. Either keep the original throughout, or replace it throughout.
    return sum(max(0, v) for v in deltas) - max(0, sum(deltas))


def swap(seq, i, j):
    other = list(seq)
    other[i] = seq[i][0], seq[j][1]
    other[j] = seq[j][0], seq[i][1]
    return other


def local_changes(seq, cross=False):
    # Preserve the clock. First keep the entire multiset within each domain.
    for i in reversed(range(len(seq))):
        for j in range(i + 1, len(seq)):
            if (seq[i][0] != seq[j][0]) == cross and seq[i][1] != seq[j][1]:
                yield i, j, swap(seq, i, j)


def falsify(pair, seqs, Y, cross=False):
    # Probe latest changes first, with no hand-picked table, time or sensor.
    tries = 0
    active = [(n, local_changes(seq, cross)) for n, seq in enumerate(seqs) if Y[n]]
    agenda = [(i, j, n, alt) for n, changes in active for i, j, alt in changes]
    for i, j, n, alt in sorted(agenda, key=lambda z: (-z[0], z[1], z[2])):
        tries += 1
        v = truth(pair, alt)
        if v[5] * Y[n] < 0:
            if alt[:i] != seqs[n][:i] or v[5] == 0:
                raise ValueError("prefix changed")
            return dict(tries=tries, rotation=n, exchange=[i, j], after=v)
    return dict(tries=tries)


def evaluate(P, seqs, rows, chosen):
    records = []
    for n, (pair, group, vote) in enumerate(zip(P, rows, chosen)):
        Y = [v[5] for v in group]
        cost = regret_floor(Y)
        if not cost:
            continue
        if not min(Y) < 0 < max(Y):
            raise ValueError("invalid regret")
        records.append(
            dict(
                index=n,
                selected=vote > 0,
                delta=Y,
                floor=cost,
                **falsify(pair, seqs, Y)
            )
        )
    return dict(
        count=len(records),
        switched=sum(r["selected"] for r in records),
        regret=sum(r["floor"] for r in records),
        attempted=sum(r["tries"] for r in records),
        reversed=sum("exchange" in r for r in records),
        longest=max(
            (r["exchange"][0] for r in records if "exchange" in r), default=None
        ),
        records=records,
    )


def verify(pair, seq, cert):
    i, j = cert["exchange"]
    other = swap(seq, i, j)

    def live(stream):
        return [[(r[2][0], r[3].loss) for r in run_one(v, stream)] for v in pair]

    # Price the two actual runs separately, independently of the audit-ledger delta.
    def value(rows):
        p, q = rows
        return sum(x[1] - y[1] for x, y in zip(p, q))

    a, b = live(seq), live(other)
    if any(x[:i] != y[:i] for x, y in zip(a, b)) or value(a) * value(b) >= 0:
        raise ValueError("no conflict at identical prefix")
    if value(b) != cert["after"][5] or value(a) != truth(pair, seq)[5]:
        raise ValueError("incorrect live delta")
    return [value(a), value(b)]


def main(cache):
    evidence = {}
    residual = {}
    for name, P in zip(LATER, extra()):
        doc = read(HERE / (name + ".json"))
        B = recover(cache, doc)
        for cap, j, off in CONTEXT:
            if j != 23:
                continue
            key = cap, j, off
            rows = outcomes(P, B, *key)
            chosen = doc["actions"][int(off)]["selected"]
            paid = sum(z[5] for v, group in zip(chosen, rows) if v > 0 for z in group)
            if paid != doc["performance"][str(key)]["selected"]["net"]:
                raise ValueError("score drift")
            record = evaluate(P, B[key], rows, chosen)
            for row in record["records"]:
                pair = P[row["index"]]
                witness = row
                if "exchange" not in row:
                    witness = falsify(pair, B[key], row["delta"], cross=True)
                    residual[str((name, cap, off, row["index"]))] = witness
                if "exchange" in witness:
                    check = verify(pair, B[key][witness["rotation"]], witness)
                    if witness is not row:
                        witness["check"] = check
            evidence[str((name, cap, off))] = record
            print(
                name,
                cap,
                off,
                {k: v for k, v in record.items() if k != "records"},
                flush=True,
            )
    put(Path(__file__).with_suffix(".json"), evidence)
    put(Path(__file__).with_name("cross_order.json"), residual)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
