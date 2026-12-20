"""Foreground evolution from reviewed fragments. No model text is executed."""
import ast
from itertools import combinations, permutations, product
import json
import random

from .proposed import matrix, sum_check, valid, MOVES, SQUARE


def parse_square(source):
    """Recognize a table and a periodic proof obligation, then enumerate one-hole edits."""
    parsed = ast.parse(source)
    if len(parsed.body) != 3 or not all(isinstance(n, ast.Assign) for n in parsed.body):
        raise ValueError("not a set, filter and obligation")
    table, condition, proof = (n.value for n in parsed.body)
    if (not isinstance(table, ast.SetComp) or len(table.generators) != 1
            or ast.unparse(table.generators[0]).strip() != "for i in range(m)"
            or ast.unparse(condition) != "z in T"
            or ast.unparse(proof) != "all((test(i ** 2) for i in range(m)))"):
        raise ValueError("unsupported proposal")
    return table.elt


def as_term(node):
    if isinstance(node, ast.Name) and node.id in ("i", "m"):
        return "z" if node.id == "i" else "m"
    if isinstance(node, ast.Constant) and node.value == 2:
        return "2"
    if isinstance(node, ast.BinOp) and type(node.op) in (ast.Mod, ast.Pow):
        a, b = as_term(node.left), as_term(node.right)
        if isinstance(node.op, ast.Mod) and b == "m":
            return ("%", a)
        if isinstance(node.op, ast.Pow) and b == "2":
            return ("square", a)
    raise ValueError("outside the arithmetic language")


def value(tree, z, m):
    if isinstance(tree, str):
        return {"z": z, "m": m, "2": 2}[tree]
    a = value(tree[1], z, m)
    return a % m if tree[0] == "%" else a*a


def edits(t):
    # Replace any subexpression by the input. Use no constants absent from the proposal.
    yield "z"
    if isinstance(t, tuple):
        for sub in edits(t[1]):
            yield (t[0], sub)


def periodic(tree):
    if isinstance(tree, str):
        return tree != "z"
    return tree[0] == "%" or periodic(tree[1])


def synthesize(source=SQUARE):
    if len(source) > 512:
        raise ValueError("proposal size")
    t = as_term(parse_square(source))
    receipts, accepted = [], []
    for term in dict.fromkeys(edits(t)):
        failure = None
        saved = 0
        for m in range(2, 65):
            T = {value(t, i, m) for i in range(m)}
            # Lowered from the model's all(test(i**2) for i in range(m)).
            miss = next((i*i for i in range(m) if value(term, i*i, m) not in T), None)
            if miss is not None:
                failure = (m, miss)
                break
            saved += sum(value(term, z, m) not in T for z in range(m))
        ok = failure is None and periodic(term) and saved > 0
        receipts.append(dict(term=term, missed_square=failure, periodic=periodic(term), useful=ok))
        if ok:
            accepted.append((saved, term))
    if not accepted:
        raise ValueError("representation exhausted")
    return t, max(accepted)[1], receipts


def compile_mask(t, term, m):
    if not 2 <= m <= 4096 or not periodic(term):
        raise ValueError("period unavailable")
    table = {value(t, i, m) for i in range(m)}
    mask = bytes(value(term, z, m) in table for z in range(m))
    # External certificate checker, using iterative addition independently of table generation.
    r = 0
    for i in range(m):
        if not mask[r]:
            raise ValueError(("lost square", i, m))
        r = (r + 2*i + 1) % m
    return mask


def reference(A):
    # Direct finite interpretation of bijection and injectivity from the frozen statement.
    r, s = len(A), len(A[0])
    edges = {(i, r+j): z for i, row in enumerate(A) for j, z in enumerate(row)}
    sums = [0]*(r+s)
    for (x, y), z in edges.items():
        sums[x] += z
        sums[y] += z
    return sorted(edges.values()) == list(range(1, r*s+1)) and len(set(sums)) == len(sums)


def classifiers(A):
    return (sum_check(A, len(A), len(A[0])), valid(A))


def training():
    for r, s in ((2, 2), (2, 3)):
        for p in permutations(range(1, r*s+1)):
            for off in (0, 1):
                yield [[p[i*s+j]+off for j in range(s)] for i in range(r)]


def combine():
    # Search all truth tables on the local model's two proposals, including constants.
    candidates = set(range(16))
    log = []
    for i, A in enumerate(training()):
        a, b = classifiers(A)
        k = int(a) + 2*int(b)
        answer = reference(A)
        survivors = {t for t in candidates if bool(t & (1 << k)) == answer}
        if len(survivors) < len(candidates):
            log.append(dict(case=i, grid=A, predictions=[a,b], label=answer, left=len(survivors)))
        candidates = survivors
    if len(candidates) != 1:
        raise ValueError("ambiguous or inconsistent verifier")
    return candidates.pop(), log


def judge(table, A):
    a, b = classifiers(A)
    return bool(table & (1 << (int(a)+2*int(b))))


def proposal(r, s):
    # Repair the model's out-of-range labelling by order-preserving rank projection.
    a = matrix(r, s)
    ordered = sorted({x for row in a for x in row})
    rank = {x: i+1 for i, x in enumerate(ordered)}
    return [[rank[x] for x in row] for row in a]


def solve(r, s, table, moves, budget, seed=None, start=None):
    a = proposal(r, s) if start is None else [list(row) for row in start]
    if judge(table, a):
        if not reference(a):
            raise RuntimeError("invalid starting witness")
        return True, 1
    if seed is None:
        it = ((x, y, x+dx, y+dy) for x, y in product(range(r), range(s))
              for dx, dy in moves if 0 <= x+dx < r and 0 <= y+dy < s and (x,y) < (x+dx,y+dy))
    else:
        rng = random.Random(seed)
        it = ((*divmod(u,s), *divmod(v,s)) for u,v in
              (rng.sample(range(r*s), 2) for _ in range(budget-1)))
    n = 1
    for x,y,u,v in it:
        if n >= budget:
            break
        a[x][y], a[u][v] = a[u][v], a[x][y]
        n += 1
        if judge(table, a):
            if not reference(a):
                raise RuntimeError("invalid witness")
            return True, n
        a[x][y], a[u][v] = a[u][v], a[x][y]
    return False, n


def evolve_moves(table):
    cases = [(r,s) for s in range(4,15) for r in range(4,s+1)]
    # Normalize undirected moves. Retain all distinct solutions before considering cost.
    bank = sorted({max((x,y),(-x,-y)) for x,y in MOVES})
    log = []
    for n in range(len(bank)+1):
        for chosen in combinations(bank, n):
            obs = [solve(r,s,table,chosen,20) for r,s in cases]
            log.append(dict(moves=chosen, solved=sum(x[0] for x in obs), calls=sum(x[1] for x in obs)))
    return max(log, key=lambda e:(e["solved"],-e["calls"],-len(e["moves"])))["moves"], log


def holdout(table, moves):
    cases = [(r,s) for s in range(15,49) for r in range(4,s+1)]
    count = [0,0,0]
    calls = [0,0,0]
    for r,s in cases:
        for k, (bank,seed) in enumerate([((),None),((),r*100+s),(moves,None)]):
            ok, used = solve(r,s,table,bank,s,seed)
            count[k] += ok
            calls[k] += used
    return dict(cases=len(cases), baseline_order=["unrepaired","random","learned"],
                solved=count, evaluations=calls)


if __name__ == "__main__":
    table, checks = combine()
    chosen, decisions = evolve_moves(table)
    print(json.dumps(dict(verifier=table, counterexamples=checks, training=decisions,
                          test=holdout(table,chosen)),indent=2))
