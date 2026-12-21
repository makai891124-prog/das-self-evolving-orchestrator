"""Recover new operators from actual model syntax, including failed candidates.
No generated Python is evaluated by the host. Tests drive the choice of bindings.
"""

from .restart import *
from itertools import permutations
from copy import deepcopy


def invent(book):
    calls = set()
    clauses = set()
    comparisons = set()
    for k, r in book.items():
        if not k.startswith("sensor"):
            continue
        f = sensor(r["text"])
        for v in ast.walk(f):
            if isinstance(v, ast.Call) and isinstance(v.args[0], ast.GeneratorExp):
                calls.add(ast.unparse(v.func))
            if isinstance(v, ast.comprehension):
                clauses.add(ast.unparse(v))
            if isinstance(v, ast.Compare):
                comparisons.add(ast.unparse(v))
    for rel in sorted(comparisons):
        for order in permutations(sorted(clauses)):
            for chain in product(sorted(calls), repeat=len(order)):
                body = rel
                for q, g in zip(chain, order):
                    body = q + "(" + body + g + ")"
                yield "def novel(A,B):\n    return " + body


def induce_metric(book):
    pairs = exams()
    raw = sorted(set(invent(book)))
    kept = list(raw)
    cuts = []
    while kept:
        best = None
        for s in kept:
            r = test_sensor(s, pairs)
            if best is None or r["correct"] > best[0]:
                best = (r["correct"], s, r)
        hits, src, record = best
        if hits == len(pairs):
            # Enumerate alternatives that have not yet been distinguished.
            final = [s for s in kept if test_sensor(s, pairs)["correct"] == hits]
            return dict(
                initial=len(raw),
                cuts=cuts,
                equivalent=len(final),
                program=min(final, key=lambda s: (len(s), s)),
                correct=hits,
            )
        if record["example"] is None:
            break
        L, R, *_ = record["example"]
        kept = [s for s in kept if test_sensor(s, [(L, R)])["correct"] == 1]
        cuts.append([L, R, len(kept)])
    raise ValueError("no survivor")


def split(book):
    # Project every top-level prefix onto its intermediate bindings and returned
    # values. Variable names, update statements and expressions are all inherited.
    for k, r in book.items():
        if k.startswith("sensor"):
            continue
        try:
            f = compile_data(r["text"])
        except Exception:
            continue
        if [a.arg for a in f.args.args] != ["X", "Y", "M"]:
            continue
        env = set()
        for i, node in enumerate(f.body):
            vars = []
            if isinstance(node, ast.Return):
                vars = (
                    node.value.elts
                    if isinstance(node.value, (ast.Tuple, ast.List))
                    else [node.value]
                )
                body = f.body[:i]
            else:
                env.update(
                    n.id
                    for n in ast.walk(node)
                    if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
                )
                vars = [ast.Name(id=v, ctx=ast.Load()) for v in sorted(env)]
                body = f.body[: i + 1]
            for z in vars:
                copy = deepcopy(f)
                copy.body = body + [
                    ast.Return(
                        value=ast.List(
                            elts=[z, ast.List(elts=[], ctx=ast.Load())], ctx=ast.Load()
                        )
                    )
                ]
                yield k, ast.unparse(ast.fix_missing_locations(copy))


def discover(book, rows):
    probes = []
    for name, o, i, task, d in rows:
        if o or i not in (1, 2):
            continue
        z, arms = start(task, d, False)
        for h in range(4):
            probes.append(z[:])
            z.append(task.buy(arms[h % 2][1 + h // 2]))
    good = {}
    full = {}
    for k, s in split(book):
        if s in full:
            continue
        full[s] = k
        try:
            vec = tuple(tuple(apply(s, z, [])[0]) for z in probes)
        except Exception:
            continue
        if vec not in good or len(s) < len(good[vec][1]):
            good[vec] = [k, s]
    return dict(raw=len(full), probe_count=len(probes), programs=list(good.values()))


def rankvec(x):
    return [round(c * 200) for c in x]


def propose_ops(bank, paid):
    return [apply(s, paid, [])[0] for k, s in bank]


def measure(paid, queries):
    # Equivalence relations between generated signals and their histories.
    # Integer coordinates are observed before domain projection.
    series = [rankvec(x) for y, x in paid] + [rankvec(x) for x in queries]
    index = len(paid)
    return [
        sum(x == y for x, y in zip(series[i], series[j])) * 1000 // len(series[0])
        for j in range(index, len(series))
        for i in range(j)
    ]


def decide(rule, X):
    return rule["left"] if X[rule["field"]] <= rule["value"] else rule["right"]


def fit(features, rewards):
    X = np.array(features, dtype=int)
    R = np.array(rewards, dtype=int)
    F = R.sum(0)
    w = int(F.argmax())
    chosen = dict(left=w, right=w, field=0, value=0, fit=int(F[w]))
    # Choose an emitted coordinate and cut over all nonconstant columns.
    for j, col in enumerate(X.T):
        ids = np.argsort(col, kind="stable")
        active = np.where(np.diff(col[ids]) != 0)[0]
        if not len(active):
            continue
        prefix = R[ids].cumsum(0)[active]
        suffix = F - prefix
        h = prefix.max(1) + suffix.max(1)
        i = h.argmax()
        if int(h[i]) > chosen["fit"]:
            chosen = dict(
                left=int(prefix[i].argmax()),
                right=int(suffix[i].argmax()),
                field=j,
                value=int(col[ids[active[i]]]),
                fit=int(h[i]),
            )
    chosen.update(static=w, static_fit=int(F[w]))
    return chosen


def train(cache):
    book = {**read(HOME28 / "responses.json"), **read(HOME28 / "restart.json")}
    rows = list(training(cache))
    m = induce_metric(book)
    print(m, flush=True)
    engine = discover(book, rows)
    pool = engine["programs"]
    print("inventory", engine["raw"], len(pool), [k for k, s in pool], flush=True)
    # Each episode owns its prefix. Counterfactual probes do not enter the
    # factual history. Re-execute the chosen prefix at the following step.
    history = [[] for r in rows]
    memory = [[] for r in rows]
    rules = []
    for stage in range(4):
        features = []
        rewards = []
        answers = []
        for i, (_, off, case, task, d) in enumerate(rows):
            paid, _ = start(task, d, False)
            for x in history[i]:
                paid.append(task.buy(x))
            opts = propose_ops(pool, paid)
            feat = measure(paid, opts)
            features.append(feat + memory[i])
            memory[i] += feat
            answers.append(opts)
            scores = []
            for z in opts:
                old = set(task.used) if isinstance(task, Table) else None
                scores.append(task.buy(z)[0])
                if old is not None:
                    task.used = old
            best = min(y for y, x in paid)
            # Dense ranks of actual improvement, with no reward for a stale tie.
            vals = [min(best, y) for y in scores]
            rewards.append([sum(v > q + 1e-10 for v in vals) for q in vals])
        rule = fit(features, rewards)
        switches = Counter()
        for h, X, opts in zip(history, features, answers):
            j = decide(rule, X)
            switches[j] += 1
            h.append(opts[j])
        rule.update(
            width=len(features[0]),
            memory_width=len(features[0]) - len(feat),
            usage=switches,
        )
        print(stage, rule, flush=True)
        rules.append(rule)
    put(
        HOME28 / "induced.json",
        dict(
            metric=m,
            operators=engine,
            rules=rules,
            incremental=len(pool) * len(rows) * len(rules),
        ),
    )


if __name__ == "__main__":
    train(Path(sys.argv[1]))
