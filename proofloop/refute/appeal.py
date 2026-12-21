"""Learn where the final linear approximation conflicts with observed downstream outcomes."""

from .learn import *


def signature38(cfg, e):
    return str(list(variables(cfg, e).values()))


def veto(ledger, cfg, e, move):
    row = ledger.get(signature38(cfg, e))
    if not row or not row["net"]:
        return move
    return int(row["net"] > 0)


def cases38():
    cfg = read(HOME / "chosen.json")
    head = read(HOME / "heads.json")[-1]
    groups = {}
    for p in ("20_halton", "20_random", "21_halton", "21_random"):
        for g in interleave([old_stream(t, p) for t in TAGS]):
            e = tuple(v["delta"]["v31"] for v in g[:4])
            y = [v["delta"]["v31"] for v in g[4:]]
            key = signature38(cfg, e)
            row = groups.setdefault(
                key, dict(e=list(e), net=0, n=0, preferred=gate(head, cfg, e))
            )
            row["n"] += len(y)
            row["net"] += sum(y)
    conflicts = sorted(
        (
            k
            for k, v in groups.items()
            if veto(groups, cfg, v["e"], v["preferred"]) != v["preferred"]
        ),
        key=lambda k: -abs(groups[k]["net"]),
    )
    return dict(groups=groups, conflicts=conflicts)


if __name__ == "__main__":
    d = cases38()
    print(
        len(d["groups"]),
        len(d["conflicts"]),
        [d["groups"][k] for k in d["conflicts"][:4]],
    )
    put(HOME / "appeals.json", d)
