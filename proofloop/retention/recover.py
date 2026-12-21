"""Recover executable stream operators from the independent experiment proposals."""

from .cells import *
from collections import defaultdict
from itertools import combinations


def fragments():
    statements = read(ROOT29 / "replies.json")
    cells = read(ROOT29 / "cells.json")
    # Discover the order relations used by the candidate erasers.
    comparisons = set()
    for k, v in statements.items():
        if not k.startswith("p"):
            continue
        tree = decode(v["text"], "probe")
        for h in ast.walk(tree):
            if isinstance(h, ast.Compare) and all(
                isinstance(x, ast.Subscript) for x in [h.left, *h.comparators]
            ):
                comparisons.add(
                    ast.unparse(
                        ast.Compare(
                            left=ast.Name(id="y"),
                            ops=h.ops,
                            comparators=[ast.Name(id="b")],
                        )
                    ).strip()
                )
    # Infer binary operations from one-step syntax. Keep size-preserving
    # operations on like units and discovered extrema reductions.
    folds = {"y"}
    changes = {"a", "x"}
    for v in cells.values():
        tree = decode(v["text"], "cell")
        for node in ast.walk(tree):
            if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
                for x, z in [("a", "x"), ("x", "a")]:
                    changes.add(
                        ast.unparse(
                            ast.BinOp(
                                left=ast.Name(id=x), op=node.op, right=ast.Name(id=z)
                            )
                        )
                    )
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id in ("min", "max")
            ):
                folds.add(node.func.id + "(b, y)")
    return sorted(comparisons), sorted(folds), sorted(changes)


def assemble(bag):
    predicates, folds, ops = bag
    # Quotient syntactic proposals by their response on all short binary packet pairs.
    seen = set()
    for b in folds:
        for pos, neg in product(ops, repeat=2):
            for c in predicates:
                s = pos if pos == neg else f"{pos} if {c} else {neg}"
                f = (s, "y if t == 0 else " + b, s)
                # Check several steps and signed rewards; include ties.
                x = np.array(list(product([-1, 1], [-7, 0, 5], repeat=3))).T
                a = v = np.zeros(len(x[0]), dtype=int)
                response = []
                for t in range(3):
                    a, v, q = eval_packet(f, x[2 * t], x[2 * t + 1], a, v, t, 0)
                    response.extend(a.tolist() + v.tolist())
                key = tuple(response)
                if key not in seen:
                    seen.add(key)
                    yield f


def rate(batch, ref, p):
    r = batch.play(p)
    v = mark(batch, r, ref)
    v["program"] = p
    return v


def recycle(cache):
    archived = read(ROOT29 / "population.json")
    stagnant = [
        tag
        for tag in archived["archive"][0]["summary"]
        if len({v["summary"][tag][0] for v in archived["archive"]}) == 1
    ]
    if not stagnant:
        raise ValueError("no stalled task")
    base = fitrows(cache)
    refs = references([r[:-1] for r in base])
    focus = [k for k, r in enumerate(base) if r[0] in stagnant]
    sub = Batch([base[k] for k in focus])
    fast = [refs[k] for k in focus]
    bag = fragments()
    rated = []
    for p in assemble(bag):
        v = rate(sub, fast, p)
        rated.append(v)
    rated.sort(
        key=lambda w: (
            -w["quality"],
            -sum(q[-1] for q in w["summary"].values()),
            w["program"],
        )
    )
    print("recovered", stagnant, bag, len(rated), rated[:1], flush=True)
    selected = []
    seen = set()
    for v in rated:
        if v["trajectory"] in seen:
            continue
        seen.add(v["trajectory"])
        selected.append(v["program"])
    # The full panel is only consulted after recovery on the failed domain.
    batch = Batch(base)
    pool = selected[:12] + [archived["rounds"][-1]["leader"]["program"]]
    full = [rate(batch, refs, p) for p in pool]
    history = []
    rng = Random(29117)
    library = sorted(
        {
            ast.unparse(n)
            for p in pool
            for s in p
            for n in ast.walk(unpack(s))
            if isinstance(n, ast.expr)
            and not isinstance(n, (ast.Call, ast.Compare))
            and not (isinstance(n, ast.Name) and n.id not in REGS)
        }
    )

    def order():
        return sorted(
            full, key=lambda v: (-v["worst"], -v["quality"], str(tuple(v["program"])))
        )

    for it in range(3):
        parents = [v["program"] for v in order()[:6]]
        count = len(full)
        codes = {tuple(v["program"]) for v in full}
        for j in range(200):
            if len(full) - count >= 10:
                break
            p = mutate(rng, library, parents)
            if p in codes:
                continue
            codes.add(p)
            try:
                full.append(rate(batch, refs, p))
            except (ValueError, TypeError, KeyError, SyntaxError):
                continue
        leader = order()[0]
        history.append(leader)
        print("recombine", it, leader, flush=True)
    put(
        ROOT29 / "recovered.json",
        dict(
            stalled=stagnant,
            grammar=bag,
            focus=rated,
            all=full,
            rounds=history,
            distinct_focus=len(selected),
        ),
    )


if __name__ == "__main__":
    recycle(Path(sys.argv[1]))
