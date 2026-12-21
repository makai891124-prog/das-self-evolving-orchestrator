"""Test suggested retention principles under relabeling, then return a distinguishing example."""

from .forge import *
from itertools import permutations


def inspect_gate(test):
    log = Counter()
    first = None
    for effects in product([-1, 0, 1], repeat=4):
        w = [max(v, 0) for v in effects]
        l = [max(-v, 0) for v in effects]
        u = accept(test, w, l)
        log.update(tests=1, keep=int(u))
        if u and max(effects) <= 0:
            log["dominated"] += 1
        if not u and min(effects) > 0:
            log["ignores"] += 1
        for other in (
            effects[1:] + effects[:1],
            (effects[1], effects[0], *effects[2:]),
        ):
            z = accept(test, [max(v, 0) for v in other], [max(-v, 0) for v in other])
            if u != z:
                log["flips"] += 1
                if not first:
                    first = [list(effects), list(other)]
        if u and accept(test, l, w):
            log["both"] += 1
        if u and min(effects) < 0:
            log["takes_loss"] += 1
    return dict(counts=log, first=first)


def net(v):
    return [sum(z[j][0] - z[j][1] for z in v.values()) for j in [0, 1]]


def test_all(cache, live=False):
    book = {} if live else read(ROOT37 / "repairs.json")
    initial = read(ROOT37 / "cycles.json")
    proposals = read(ROOT37 / "ideas.json")
    rows = list(development(cache))
    gates = {}
    for k, v in initial.items():
        if k.startswith("keep") and isinstance(v, list):
            gates[k] = inspect_gate(decode(proposals[k]["text"], "keep"))
    paired = [
        (k, net(v))
        for k, v in initial.items()
        if not k.startswith("keep") and "error" not in v
    ]
    changes = {}
    for i in range(5):
        k = "law" + str(i)
        msg = (
            "Return Python only def keep(W,L): propose an adoption criterion, boolean. W and L are equal length integer lists, wins and losses per domain. Previous code compared whole lists lexicographically, changing the verdict under mere presentation order. Stress receipts for last two rules "
            + str(list(gates.values())[-2:])
            + ". Each entry in first is net gain by domain and its permutation. Invent a meaningful standard and test for transfer. Do not prescribe an order. List comprehensions, sum, min, max, len, range, all, any. Under four lines. No imports, floats or division."
        )
        txt = request(
            LIVE37 if live else None, book, k, msg, 370303 + 2 * i, 132, 0.1 + 0.14 * i
        )
        try:
            report = inspect_gate(decode(txt, "keep"))
        except Exception as e:
            report = dict(error=type(e).__name__ + " " + str(e)[:46])
        gates[k] = report
        print(k, report, flush=True)
        k = "pivot" + str(i)
        msg = (
            facts()
            + " Write Python def move(q,u,v): generate a new query vector. q is a baseline proposal, u best paid vector, v most recent observation, all equal-length integer lists in [-1000,1000]. Return one integer list of same length. Previous attempts based on q plus u minus v stagnated. Recent results [immediate net wins,delayed net wins]: "
            + str(paired[-6:])
            + ". Invent a genuinely different operation using relations across coordinates. Preserve length and caller clips. Under four lines. Use integer arithmetic, list comprehensions, range, len, sum, abs, min, max. No imports, floats or division."
        )
        txt = request(
            LIVE37 if live else None, book, k, msg, 370304 + 2 * i, 141, 0.32 + 0.14 * i
        )
        try:
            report = score(decode(txt, "move"), rows)
            paired.append((k, net(report)))
        except Exception as e:
            report = dict(error=type(e).__name__ + " " + str(e)[:62])
        changes[k] = report
        print(k, report, flush=True)
    eligible = [
        k
        for k, v in gates.items()
        if "counts" in v
        and not any(v["counts"][t] for t in ["dominated", "ignores", "flips", "both"])
    ]
    put(ROOT37 / "repairs.json", book)
    put(
        ROOT37 / "checks.json",
        dict(gates=gates, eligible=eligible, changes=changes, paired=paired),
    )


if __name__ == "__main__":
    test_all(Path(sys.argv[1]), len(sys.argv) > 2)
