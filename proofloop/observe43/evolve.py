"""Evolve observations by residual pair error, retaining the genealogy of every proposal."""

from .language import *
import math, random


def encode(values):
    return [
        int(round(100000 * math.asinh(v))) if v is not None else -4000000
        for v in values
    ]


def change(t, rng):
    # Insert, rewire, replace, or cross two operations at a self-selected node.
    if isinstance(t, tuple) and rng.randrange(2):
        j = rng.randrange(1, len(t))
        return (*t[:j], change(t[j], rng), *t[j + 1 :])
    if rng.randrange(4):
        return (rng.choice(UNARY), t)
    op = rng.choice(BINARY)
    v = rng.choice(["X", "y"])
    return (op, t, ("rank", "y") if op == "by" else (rng.choice(UNARY), v))


def lower(reply):
    # Recover a return expression without executing wrappers. No attribute lookup.
    s = "\n".join(z for z in reply.splitlines() if not z.strip().startswith("```"))
    if s.strip().startswith("["):
        s = "\n".join(json.loads(s))
    body = ast.parse(s).body
    if len(body) != 1:
        raise ValueError()
    a = body[0]
    if isinstance(a, ast.FunctionDef):
        if len(a.body) != 1 or not isinstance(a.body[0], ast.Return):
            raise ValueError()
        a = a.body[0]
    if not isinstance(a, (ast.Return, ast.Expr)):
        raise ValueError()

    def emit(t):
        if isinstance(t, ast.Name):
            return t.id
        if isinstance(t, ast.Subscript) and ast.unparse(t.slice) in ("0", "-1"):
            return ("first" if ast.unparse(t.slice) == "0" else "last", emit(t.value))
        if isinstance(t, ast.BinOp) and type(t.op) in (ast.Sub, ast.Add, ast.Mult):
            return (
                {ast.Sub: "sub", ast.Add: "add", ast.Mult: "mul"}[type(t.op)],
                emit(t.left),
                emit(t.right),
            )
        if isinstance(t, ast.Call) and not t.keywords:
            if isinstance(t.func, ast.Attribute) and not t.args:
                return (t.func.attr, emit(t.func.value))
            if isinstance(t.func, ast.Name):
                return (t.func.id, *(emit(v) for v in t.args))
        raise ValueError()

    return show(parse43(show(emit(a.value))))


def synthesize(rows):
    pairs = conflicts(rows)
    sample = [arrays(rows[j]["raw"]) for pair in pairs for j in pair]
    rng = random.Random(43708)
    pool = {}
    winners = []
    rounds = []
    sources = [o["program"] for o in read(HERE / "generated.json") if "program" in o]
    for item in read(HERE / "sources.json").values():
        try:
            sources.append(lower(item["text"]))
        except (SyntaxError, ValueError, TypeError):
            pass
    active = list(dict.fromkeys(["X", "y"] + sources))
    seen = set()
    for epoch in range(5):
        gen = {}
        if not epoch:
            gen = {s: None for s in active}
        while len(gen) < 100:
            parent = rng.choice(active)
            t = parse43(parent)
            for _ in range(1 + rng.randrange(3)):
                t = change(t, rng)
            s = show(t)
            if s in seen or s in gen:
                continue
            try:
                parse43(s)
            except ValueError:
                continue
            gen[s] = parent
        seen.update(gen)
        mat = np.array([encode(observe(gen, x, y)) for x, y in sample], dtype=np.int64)
        for col, (s, parent) in enumerate(gen.items()):
            vals = mat[:, col]
            if vals.min() == -4000000:
                continue
            d = np.sign(vals[::2] - vals[1::2])
            if not d.any():
                continue
            inherited = parent in pool and pool[parent]["model"]
            pool[s] = dict(
                parent=parent,
                generation=epoch,
                model=(s in sources or inherited),
                direction=d.tolist(),
            )
        D = np.array([z["direction"] for z in pool.values()])
        # Discover hard pairs from mistakes of the previous voters. No task or group feature.
        margin = np.zeros(len(pairs), dtype=int)
        picked = []
        for _ in range(min(28, len(pool))):
            gains = D @ (1 + 3 * (margin <= 0) + (margin < 0))
            score = np.abs(gains) * 100 - np.array([len(s) for s in pool])
            for i, sgn in picked:
                score[(D == D[i]).all(axis=1) | (D == -D[i]).all(axis=1)] = -10000
            k = int(np.argmax(score))
            if score[k] < -300:
                break
            sign = 1 if gains[k] >= 0 else -1
            margin += D[k] * sign
            picked.append((k, sign))
        active = [list(pool)[j] for j, _ in picked]
        rounds.append(
            dict(
                epoch=epoch,
                valid_discriminators=len(pool),
                separable=int(np.any(D != 0, axis=0).sum()),
                majority=int((margin > 0).sum()),
                tied=int((margin == 0).sum()),
                elected=list(zip(active, [s for j, s in picked])),
            )
        )
        print(
            "EVOLVE",
            epoch,
            len(pool),
            rounds[-1]["separable"],
            rounds[-1]["majority"],
            active[0],
            flush=True,
        )
        active += ["X", "y"]
    cols = list(
        dict.fromkeys(
            [s for rnd in reversed(rounds) for s, _ in rnd["elected"][:9]]
            + [s for s in sources if s in pool]
        )
    )
    return dict(rounds=rounds, columns=cols, genes=pool, attempts=len(seen))


def design(folder):
    rows = list(cases(folder))
    g = synthesize(rows)
    put(HERE / "genes.json", g)
    features = [encode(observe(g["columns"], *arrays(r["raw"]))) for r in rows]
    assert all(min(x) > -4000000 for x in features)
    put(folder / "features.json", features)
    put(
        HERE / "matrix.json",
        dict(rows=len(rows), width=len(features[0]), sha=digest(features)),
    )


if __name__ == "__main__":
    design(Path(sys.argv[1]))
