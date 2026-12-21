"""Separate two tasks inferred from ranked improvement histories. Hidden states remain opaque."""

from .discover import *


def combine(w, a):
    readout = decode(w, "retain")
    action = decode(a, "act")
    if [v.arg for v in readout.args.args] != ["x", "y", "m"] or [
        v.arg for v in action.args.args
    ] != ["v", "t"]:
        raise ValueError("signature")

    class Wire(ast.NodeTransformer):
        def visit_Return(self, node):
            if (
                not isinstance(node.value, (ast.List, ast.Tuple))
                or len(node.value.elts) != 2
            ):
                raise ValueError("pair")
            return [
                ast.Assign(
                    targets=[
                        ast.Tuple(
                            elts=[
                                ast.Name(id="state30", ctx=ast.Store()),
                                ast.Name(id="v", ctx=ast.Store()),
                            ],
                            ctx=ast.Store(),
                        )
                    ],
                    value=node.value,
                ),
                *deepcopy(action.body),
            ]

    class Pack(ast.NodeTransformer):
        def visit_Return(self, node):
            return ast.Return(
                value=ast.Tuple(
                    elts=[ast.Name(id="state30", ctx=ast.Load()), node.value],
                    ctx=ast.Load(),
                )
            )

    action = Pack().visit(deepcopy(action))
    f = Wire().visit(deepcopy(readout))
    f.name = "step"
    f.args.args.insert(2, ast.arg(arg="t"))
    return ast.unparse(ast.fix_missing_locations(f))


def fit(w, r):
    f = decode(w, "retain")
    points = [[1, -1, 1, -1], [-1, 1, 1, 1], [-1, 1, 1, -1], [1, -1, -1, 1]]
    hit = 0
    for ys in product([-21, -5, 0, 2], repeat=3):
        m = []
        for j, y in enumerate(ys):
            m, v = interpret(f, points[j], y, m)
            bound(m, len(points[j]))
            hit += int(
                v
                in [
                    points[h]
                    for h in range(j + 1)
                    if sum(k > ys[h] for k in ys[: j + 1]) < r
                ]
            )
    return hit


def infer(cache, gpu=None):
    if gpu:
        gpu.mkdir(parents=True, exist_ok=True)
    book = {} if gpu else read(HOME / "parts.json")
    data = read(HOME / "discovery.json")
    rows = train(cache)
    ref = references([row[:-1] for row in rows])
    k, r = [data["evidence"][n] for n in ("distance", "rank")]
    stores = {}
    acts = {}
    assembled = {}
    programs = {}
    seen = set()
    leaders = []
    fb = ""
    for it in range(3):
        for j in range(2):
            prompt = f"""Write ONLY def retain(x,y,m): for streaming Python. Each call gives ONE flat list x of integers, ONE integer y giving this list's score (can be negative), m is your own state (initially []). Return a pair (new_state, winning_list) on each call. winning_list must be the flat list whose score ranks {r} among all calls so far (1 means largest y). Invent the smallest sufficient state using lists and integers. No history available other than your state. Use less than 8 lines, no imports, no methods, no sorting. """
            key = f"w{it}{j}"
            s = request(
                gpu,
                book,
                key,
                prompt
                + ["Prefer old entries if tied.", "Prefer new entries if tied."][j]
                + fb,
                31000 + 10 * it + j,
                215,
                0.16 + j * 0.24,
            )
            try:
                stores[key] = dict(hit=fit(s, r))
            except Exception as e:
                stores[key] = dict(error=type(e).__name__ + " " + str(e)[:52])
            print(key, stores[key], flush=True)
        a = f"a{it}"
        prompt = f"""Write only def act(v,t): v is ONE flat list of nonzero integers, t an arbitrary nonnegative integer. Return a copy with exactly {k} element signs changed. Choose a different modification at each t whenever possible. Works for every length including one. Invent your own deterministic method. Only lists and ints, no methods, imports, helper functions or randomness. At most 6 lines. Do not repeat this prior code: """
        s = request(
            gpu,
            book,
            a,
            prompt + str([book[u]["text"][:310] for u in acts]),
            31110 + it,
            206,
            0.28 + 0.2 * it,
        )
        try:
            f = decode(s, "act")
            point = [2, -1, 3, -2, 7, -6]
            hits = [interpret(f, point, t) for t in range(13, 17)]
            acts[a] = dict(
                correct=sum(
                    sum(v != w for v, w in zip(p, point)) == k
                    and len(p) == len(point)
                    and all(abs(v) == abs(w) for v, w in zip(p, point))
                    for p in hits
                ),
                different=len(set(map(tuple, hits))),
            )
        except Exception as e:
            acts[a] = dict(error=type(e).__name__ + " " + str(e)[:52])
        print(a, acts[a], flush=True)
        for b, j in product(stores, acts):
            if (
                stores[b].get("hit") != 192
                or acts[j].get("correct") != 4
                or b + j in assembled
            ):
                continue
            try:
                src = combine(book[b]["text"], book[j]["text"])
                if src in seen:
                    continue
                seen.add(src)
                programs[b + j] = src
                assembled[b + j] = grade(src, rows, ref)
                print(b + j, assembled[b + j], flush=True)
            except Exception as e:
                assembled[b + j] = dict(error=type(e).__name__)
        live = [key for key, v in assembled.items() if "error" not in v]
        leader = (
            min(
                live,
                key=lambda key: (
                    -assembled[key]["scores"]["bits"][0],
                    -assembled[key]["average"],
                    assembled[key]["peak"],
                    key,
                ),
            )
            if live
            else None
        )
        leaders.append(leader)
        fb = " Previous state tests /192: " + str(stores)[-550:]
    put(HOME / "parts.json", book)
    put(
        HOME / "programs.json",
        dict(
            stores=stores,
            acts=acts,
            leader=leaders,
            scores=assembled,
            programs=programs,
        ),
    )


if __name__ == "__main__":
    infer(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
