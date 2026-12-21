"""Local model and executable challenger. Only compact rechecked predicates can reach the hot path."""

from .logic import *
from ..renew_paths import recover, observations, points, measure, setup, exact
from ..horizon.evolve import request
from ..summit.program import run
from collections import Counter
import json, sys


def clauses(text):
    try:
        items = json.loads(text.strip().strip(chr(96)).removeprefix("json").strip())
        if type(items) != list:
            return []
    except ValueError:
        return []
    good = []
    for s in items[:14]:
        if type(s) != str:
            continue
        try:
            t = ast.unparse(parsed(s.strip()))
            parsed(t)
        except (ValueError, TypeError, SyntaxError, z3.Z3Exception):
            continue
        if t not in good:
            good.append(t)
    return good


def compile_expr(n):
    if isinstance(n, ast.Name):
        i = NAMES.index(n.id)
        return lambda p: p[i]
    if isinstance(n, ast.Constant):
        return lambda p: n.value
    if isinstance(n, ast.BoolOp):
        f = [compile_expr(t) for t in n.values]
        if isinstance(n.op, ast.And):
            return lambda p: all(g(p) for g in f)
        return lambda p: any(g(p) for g in f)
    if isinstance(n, ast.UnaryOp):
        f = compile_expr(n.operand)
        return (lambda p: -f(p)) if isinstance(n.op, ast.USub) else (lambda p: not f(p))
    if isinstance(n, ast.Compare):
        a, b, op = n.left, n.comparators[0], n.ops[0]
    else:
        a, b, op = n.left, n.right, n.op
    l = compile_expr(a)
    r = compile_expr(b)
    fn = OPS[type(op)]
    return lambda p: fn(l(p), r(p))


@lru_cache(None)
def fun(expr):
    return compile_expr(parsed(expr))


def debt(cache):
    seq = observations(points(*recover(cache, "continuation")))
    earlier, stats = measure(seq, "tree", *setup())
    owed = [(k, p) for (k, p, _, _), v in zip(seq, earlier) if exact(k, p) and not v]
    if len(owed) != 1310:
        raise ValueError("historical error")
    branches = Counter()
    for key, p in owed:
        for side, src in enumerate(key[:2]):
            if not p[6 + side]:
                branches[
                    (
                        SOURCES.index(src),
                        side,
                        (p[:4] if side == 0 else (0,) * 4)
                        + (p[4 + side], p[8], key[2]),
                    )
                ] += 1
    return owed, branches


def prove_pool(src, blank, pool):
    active, bad = eliminate(src, blank, pool)
    return shrink(src, blank, active), bad


def natural(src):
    base = atoms(src)
    return list(
        dict.fromkeys(base + ["t > 0 and (" + q + ")" for q in base if len(q) < 130])
    )


def independent(key, p, rules):
    for side, s in enumerate(key[:2]):
        if p[6 + side]:
            continue
        v = (p[:4] if not side else (0,) * 4) + (p[4 + side], p[8], key[2])
        if not any(fun(q)(v) for q in rules[SOURCES.index(s)][side]):
            return False
    return True


def evolve(cache, folder=None):
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
    archived = {} if folder else read(HERE / "generation.json")
    owed, branches = debt(cache)
    rules = [[[], []] for s in SOURCES]
    generations = []
    tried = set()
    cumulative = {}
    for gen in range(4):
        misses = Counter()
        for (idx, side, p), n in branches.items():
            if (idx, side) not in tried and not any(
                fun(q)(p) for q in rules[idx][side]
            ):
                misses[idx, side] += n
        i, h = max(misses, key=misses.get)
        tried.add((i, h))
        src = SOURCES[i]
        sample = Counter(
            {p: w for (idx, side, p), w in branches.items() if (idx, side) == (i, h)}
        )
        lead = sample.most_common(3)
        task = (
            "Find an inductive predicate over x,y,a,b,t,d,k (these names only). Nonnegative integers. At t=0 action k. Else execute the policy with next domain d or d+1. A -1 exit is always safe. Action 0 must preserve the predicate after t increases by one and d takes the chosen value. Other actions and arithmetic faults refute it. "
            + (
                "Masked, x,y,a,b always zero."
                if h
                else "x,a unchanged after action 0, y,b can increase."
            )
            + " Policy "
            + src
            + " Current uncovered [state,count]: "
            + str(lead)
            + ". Prior round "
            + str(cumulative)[0:420]
        )
        proposed = []
        orders = []
        for j in range(3):
            suffix = [
                "Write eight diverse candidate invariant strings.",
                "Write six short invariants combining two comparisons.",
                "Give four surprising guarded invariants. Try arithmetic.",
            ][j]
            text = request(
                folder,
                archived,
                "g%d_%d" % (gen, j),
                task
                + suffix
                + " JSON array of Python boolean expression strings only, no functions. Allowed comparisons, and or not, + - * %.",
                23100 + 10 * gen + j,
                235,
                0.48,
            )
            proposed += clauses(text)
        text = request(
            folder,
            archived,
            "probe%d" % gen,
            task
            + " Construct up to eight pairs of variable indices (0..6) to exchange in a state to challenge these predicates: "
            + str(proposed[:5])
            + ". JSON array of pairs of indices.",
            23400 + gen,
            150,
            0.49,
        )
        try:
            probes = json.loads(
                text.strip().strip(chr(96)).removeprefix("json").strip()
            )
            for pair in probes:
                if (
                    type(pair) == list
                    and len(pair) == 2
                    and all(type(v) == int and 0 <= v <= 6 for v in pair)
                    and pair[0] != pair[1]
                ):
                    orders.append(pair)
        except (ValueError, TypeError):
            pass
        proposed = list(dict.fromkeys(proposed))
        # The model can only add clauses. Its counterfactuals test their empirical scope.
        cases = set()
        for p, w in lead:
            for a, b in orders:
                z = list(p)
                z[a], z[b] = z[b], z[a]
                if z[-1] <= 6 and (not h or not any(z[:4])):
                    cases.add(tuple(z))
        attacks = Counter()
        for p in cases:
            if any(fun(q)(p) for q in proposed):
                attacks["predicted"] += 1
                for D in (p[5], p[5] + 1):
                    try:
                        r = e.decide(src, *p[:5], D, p[-1]) if p[4] else p[-1]
                    except Exception:
                        r = 7
                    if r not in (-1, 0):
                        attacks["disproved"] += 1
                        break
        new, bad = prove_pool(src, h, proposed)
        # A separate solver identifies destructive transitions and trims each union.
        base = natural(src)
        auto, _ = prove_pool(src, h, base)
        mix, _ = prove_pool(src, h, proposed + base)

        def quality(v):
            return sum(n for p, n in sample.items() if any(fun(q)(p) for q in v))

        choice = max([new, auto, mix], key=lambda v: (quality(v), -sum(map(len, v))))
        rules[i][h] = choice
        cumulative = dict(
            target=[i, h],
            proposed=len(proposed),
            retained=new,
            exposed=attacks["disproved"],
            joint=sum(independent(k, p, rules) for k, p in owed),
        )
        detail = dict(
            cumulative,
            orders=orders,
            attempts=len(cases),
            attacks=attacks,
            coverage=list(map(quality, [new, auto, mix])),
            pool=proposed,
            selected=choice,
        )
        generations.append(detail)
        print(gen, cumulative, detail["coverage"], flush=True)
    # Apply the learned proposal library to all branches, including unseen pairings.
    expanded = []
    learned = list(dict.fromkeys(q for r in generations for q in r["pool"]))
    for i, src in enumerate(SOURCES):
        both = []
        for h in (0, 1):
            auto, _ = prove_pool(src, h, natural(src))
            combined, _ = prove_pool(src, h, learned + natural(src))
            options = [auto, combined, rules[i][h]]

            def rank(v):
                n = sum(
                    w
                    for (j, b, p), w in branches.items()
                    if i == j and b == h and any(fun(q)(p) for q in v)
                )
                return (n, -sum(map(len, v)))

            both.append(max(options, key=rank))
        expanded.append(both)
    result = dict(
        history=generations,
        rules=expanded,
        covered=sum(independent(k, p, expanded) for k, p in owed),
    )
    put(HERE / "generation.json", archived)
    put(HERE / "learned.json", result)
    print("unassisted coverage", result["covered"], flush=True)


if __name__ == "__main__":
    evolve(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
