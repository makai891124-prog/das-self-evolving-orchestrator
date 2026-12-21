"""Falsify attempted repairs over an enumerated input space. Keep the full actor fixed until an implementation agrees."""

from .correct import *
from copy import deepcopy


def arena():
    for n in (1, 2):
        V = list(product([-1, 0, 1], repeat=n))
        for x, v in product(V, repeat=2):
            for y, z in product([-1, 1], repeat=2):
                yield [list(x), list(v)], [y, z]
    for k in range(1, 8):
        yield [[j * (-1) ** j for j in range(k)], [1] * k, [-1] * k], [2, 2, 2]


def inspect_cases(func, w, a):
    tr = [row for X, Y in arena() for row in observe(func, w, a, X, Y)]
    wrong = [row for row in tr if row[2] != row[4] or row[3] != row[5]]
    return dict(total=len(tr), incorrect=len(wrong), first=wrong[0] if wrong else None)


def manufacture(x):
    # All single local rewrites at discovered writes to the formal input.
    f = decode(x, "act")
    for i, stmt in enumerate(f.body):
        writes = [
            n
            for n in ast.walk(stmt)
            if isinstance(n, ast.Subscript)
            and isinstance(n.ctx, ast.Store)
            and isinstance(n.value, ast.Name)
        ]
        for w in writes:
            for name in sorted(
                {arg.arg for arg in f.args.args if arg.arg == w.value.id}
            ):
                g = deepcopy(f)
                g.body.insert(i, ast.parse(name + " = " + name + "[:]").body[0])
                yield ast.unparse(g)


def rerun(cache, gpu=None):
    if gpu:
        gpu.mkdir(parents=True, exist_ok=True)
    book = read(HOME / "parts.json")
    data = read(HOME / "correction.json")
    saved = {} if gpu else read(HOME / "revision.json")
    leader = data["leader"]
    w, a = pair(book, leader)
    writer = book[leader[:3]]["text"]
    proposal = book[leader[3:]]["text"]
    original = decode(data["sources"]["initial"], "step")
    base = inspect_cases(original, w, a)
    report = {}
    valid = {}
    judges = {}
    cases = []
    for X, Y in arena():
        for u, v, m, q, ref, g in observe(original, w, a, X, Y):
            cases.extend([(u, v, m, q, ref, g), (u, v, ref, g, ref, g)])
    message = str(base["first"])
    for it in range(3):
        key = f"patch{it}"
        src = request(
            gpu,
            saved,
            key,
            "Return ONLY a single def act(v,t): with EXACTLY the same return value as this function. The same v is used in long-term state. The function must NEVER modify its argument. Fix that bug. No imports. No helper or tests.\n"
            + proposal
            + "\nObserved disagreement (X,Y,state,action,reference_state,reference_action) "
            + message,
            31900 + it,
            186,
            0.15 + 0.13 * it,
        )
        for name, fix in [(key, src)] + (
            [(f"mechanical{j}", v) for j, v in enumerate(manufacture(proposal))]
            if it == 0
            else []
        ):
            try:
                new = combine(writer, fix)
                result = inspect_cases(decode(new, "step"), w, a)
                if result["incorrect"] == 0:
                    valid[name] = new
                report[name] = result
            except Exception as ex:
                report[name] = dict(error=type(ex).__name__)
        message = str(report[key])[:360]
        c = f"oracle{it}"
        test = request(
            gpu,
            saved,
            c,
            "Write ONLY one pure Python function def valid(X,Y,m): return a bool. Derive a mathematical invariant characterizing the final state of this streaming algorithm without calling or replaying the algorithm. X is a nonempty history of lists x, Y their scores y. m is a proposed state. Check ALL fields exactly. Handle ties and negative scores. No methods, no imports, no lambda. Original writer:\n"
            + writer
            + "\nPrior validator error counts "
            + str(judges)[-400:],
            31920 + it,
            235,
            0.16 + it * 0.17,
        )
        try:
            judges[c] = metrics(cases, decode(test, "valid"))
        except Exception as ex:
            judges[c] = dict(error=type(ex).__name__)
        print(key, report[key], judges[c], flush=True)
    rows = train(cache)
    eligible = []
    for key, src in valid.items():
        trace = []
        for r in rows:
            paid = start(r[3], r[4], r[5])[0]
            trace += observe(
                decode(src, "step"),
                w,
                a,
                [rankvec(x) for y, x in paid],
                [scalar(y) for y, x in paid],
            )
        errors = sum(m != ref or q != g for X, Y, m, q, ref, g in trace)
        report[key]["stream_errors"] = errors
        if not errors:
            eligible.append(key)
    chosen = min(eligible, key=lambda k: (k.startswith("mechanical"), len(valid[k]), k))
    best = min(
        [k for k in judges if "error" not in judges[k]],
        key=lambda k: (
            judges[k].get("accept_bad", 0) + judges[k].get("reject_good", 0),
            k,
        ),
        default=None,
    )
    print("selected", chosen, best, flush=True)
    put(HOME / "revision.json", saved)
    put(
        HOME / "fixed.json",
        dict(
            initial=base,
            attempts=report,
            chosen=chosen,
            source=valid[chosen],
            judges=judges,
            oracle=best,
        ),
    )


if __name__ == "__main__":
    rerun(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
