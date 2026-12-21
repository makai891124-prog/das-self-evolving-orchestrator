"""Interpret model-authored streaming cells over packed, independent episodes."""

from .stream import *
from random import Random
from itertools import product
from copy import deepcopy
import operator

REGS = "x y a b t i".split()
OPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Lt: operator.lt,
    ast.Gt: operator.gt,
    ast.Eq: operator.eq,
    ast.NotEq: operator.ne,
    ast.LtE: operator.le,
    ast.GtE: operator.ge,
    ast.FloorDiv: operator.floordiv,
    ast.Mod: operator.mod,
    ast.And: np.logical_and,
    ast.Or: np.logical_or,
}
CAP = 1000000


def inline(text):
    f = decode(text, "cell")
    if [a.arg for a in f.args.args] != REGS:
        raise ValueError("signature")
    env = {}

    class Bind(ast.NodeTransformer):
        def visit_Name(self, n):
            return deepcopy(env.get(n.id, n))

    def expand(x):
        v = Bind().visit(deepcopy(x))
        if len(list(ast.walk(v))) > 95:
            raise ValueError("long")
        return v

    for cmd in f.body:
        if (
            isinstance(cmd, ast.Assign)
            and len(cmd.targets) == 1
            and isinstance(cmd.targets[0], ast.Name)
        ):
            env[cmd.targets[0].id] = expand(cmd.value)
        elif (
            isinstance(cmd, ast.Return)
            and isinstance(cmd.value, (ast.List, ast.Tuple))
            and len(cmd.value.elts) == 3
        ):
            return tuple(ast.unparse(expand(x)) for x in cmd.value.elts)
        else:
            raise ValueError("only assignments and return")
    raise ValueError("missing outputs")


@lru_cache(None)
def unpack(s):
    return ast.parse(s, mode="eval").body


def eval_packet(program, x, y, a, b, t, i):
    env = dict(zip(REGS, [x, y, a, b, t, i]))

    def cap(v):
        return np.minimum(CAP, np.maximum(-CAP, v))

    def term(z):
        if isinstance(z, ast.Name):
            return env[z.id]
        if isinstance(z, ast.Constant) and type(z.value) is int and abs(z.value) <= CAP:
            return np.int64(z.value)
        if isinstance(z, ast.UnaryOp) and isinstance(z.op, ast.USub):
            return -term(z.operand)
        if isinstance(z, ast.BinOp):
            v, w = term(z.left), term(z.right)
            if isinstance(z.op, (ast.Mod, ast.FloorDiv)) and np.any(w == 0):
                raise ValueError("unsafe divisor")
            return cap(OPS[type(z.op)](v, w))
        if isinstance(z, ast.IfExp):
            return np.where(term(z.test), term(z.body), term(z.orelse))
        if isinstance(z, ast.Compare) and len(z.ops) == 1:
            return OPS[type(z.ops[0])](term(z.left), term(z.comparators[0])) * np.int64(
                1
            )
        if isinstance(z, ast.BoolOp) and len(z.values) == 2:
            return OPS[type(z.op)](*(term(n) for n in z.values)) * np.int64(1)
        if isinstance(z, ast.Call) and isinstance(z.func, ast.Name) and not z.keywords:
            fn = z.func.id
            if fn == "abs" and len(z.args) == 1:
                return np.abs(term(z.args[0]))
            if fn in ("min", "max") and len(z.args) == 2:
                return (np.minimum if fn == "min" else np.maximum)(
                    term(z.args[0]), term(z.args[1])
                )
        raise ValueError(type(z).__name__)

    return tuple(np.broadcast_to(term(unpack(s)), x.shape) for s in program)


class Batch:
    def __init__(self, rows):
        self.rows = rows
        self.dims = [len(d[0][0]) for tag, label, off, t, d, rev in rows]
        self.width = max(self.dims)
        self.index = np.arange(self.width)[None, :]
        self.shape = (len(rows), self.width)
        self.labels = [x[0] for x in rows]
        if len(set(id(t) for _, _, _, t, _, _ in rows)) != len(rows):
            raise ValueError("aliased environments")

    def encode(self, packets):
        X = np.zeros(self.shape, dtype=np.int64)
        Y = np.zeros((len(packets), 1), dtype=np.int64)
        for j, (loss, x) in enumerate(packets):
            X[j, : len(x)] = rankvec(x)
            Y[j] = scalar(loss)
        return X, Y

    def play(
        self,
        program,
        mask=None,
        mode="ordinary",
        horizon=18,
        record=False,
        offset=0,
        seed=None,
        continuation=False,
        counter=0,
    ):
        if horizon != 18:
            raise ValueError("budget")
        paid = [start(task, d, rev)[0] for _, _, _, task, d, rev in self.rows]
        trace = [set(tuple(x) for y, x in z) for z in paid]
        dup = [0] * len(paid)
        a = b = np.zeros(self.shape, dtype=np.int64)
        if seed is not None:
            a, b = seed
            if a.shape != self.shape or b.shape != self.shape:
                raise ValueError("carry")
        memories = []
        for t in range(horizon - 1):
            x, y = self.encode([g[t] for g in paid])
            if t == 13 and mode == "wipe":
                a = b = np.zeros(self.shape, dtype=np.int64)
            if t == 13 and record:
                memories = [
                    (u[:dim].tolist(), v[:dim].tolist())
                    for u, v, dim in zip(a, b, self.dims)
                ]
            if t < 13 and mode == "hide_y":
                y = np.zeros_like(y)
            if t < 13 and mode == "hide_x":
                x = np.zeros_like(x)
            if t < 13 and mode == "shuffle_y":
                y = self.encode([g[(t + 1) % 13] for g in paid])[1]
            if mode == "stateless":
                a = b = np.zeros(self.shape, dtype=np.int64)
            if t == 13 and mode in ("drop_a", "drop_b"):
                if mode == "drop_a":
                    a = np.zeros_like(a)
                else:
                    b = np.zeros_like(b)
            A, B, q = eval_packet(
                program, x, y + offset, a, b, np.int64(t + counter), self.index
            )
            if mask is not None and t < 13:
                select = np.array([t not in drop for drop in mask])[:, None]
                A = np.where(select, A, a)
                B = np.where(select, B, b)
            a, b = A, B
            if t >= 13:
                Q = np.clip(q, -1000, 1000) / 200
                for j, (_, _, _, task, _, _) in enumerate(self.rows):
                    obs = task.buy(Q[j, : self.dims[j]].tolist())
                    paid[j].append(obs)
                    dup[j] += int(tuple(obs[1]) in trace[j])
                    trace[j].add(tuple(obs[1]))
        if continuation:
            x, y = self.encode([g[-1] for g in paid])
            a, b, _ = eval_packet(
                program, x, y + offset, a, b, np.int64(17 + counter), self.index
            )
        out = []
        for j, (_, _, _, task, _, _) in enumerate(self.rows):
            z = paid[j]
            row = dict(
                loss=task.finish(z),
                repeat=dup[j],
                path=[tuple(round(p, 8) for p in x) for y, x in z[14:]],
                prefix=[scalar(y) for y, x in z[:13]],
            )
            if record:
                row.update(
                    memory=memories[j], last=(scalar(z[13][0]), rankvec(z[13][1]))
                )
            out.append(row)
        return (out, (a, b)) if continuation else out


def fitrows(cache):
    # The first old input for each objective. A distinct task object per row.
    return [(a, k, o, t, d, False) for a, k, o, t, d in development(cache) if not o]


def mark(batch, rows, base):
    tally = defaultdict(list)
    for label, z, b in zip(batch.labels, rows, base):
        tally[label].append([diff(z["loss"], v) for v in b] + [4 - z["repeat"]])
    res = {k: list(map(sum, zip(*v))) for k, v in tally.items()}
    rates = {k: sum(res[k][:3]) / (3 * len(v)) for k, v in tally.items()}
    return dict(
        summary=res,
        worst=round(min(rates.values()), 7),
        quality=round(mean(rates.values()), 7),
        trajectory=sha256(json.dumps([r["path"] for r in rows]).encode()).hexdigest(),
    )


def mutate(rng, pool, parents):
    parent = list(rng.choice(parents))
    slot = rng.randrange(3)
    if rng.randrange(2) == 0:
        parent[slot] = rng.choice(pool)
    else:
        root = deepcopy(unpack(parent[slot]))
        nodes = [z for z in ast.walk(root) if isinstance(z, ast.expr)]
        selected = rng.choice(nodes)
        new = deepcopy(unpack(rng.choice(pool)))

        class Swap(ast.NodeTransformer):
            def visit(self, node):
                return new if node is selected else super().visit(node)

        parent[slot] = ast.unparse(Swap().visit(root))
    return tuple(parent)


def evolve_cells(cache, folder):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(ROOT29 / "cells.json")
    failure = read(ROOT29 / "generations.json")
    evidence = Counter(v.get("error", "ok") for v in failure["traces"].values())
    batch = Batch(fitrows(cache))
    base = references([r[:-1] for r in batch.rows])
    report = []
    archive = {}
    residuals = []
    rejected = {}
    feedback = (
        "Earlier model attempts: "
        + str(evidence)
        + ". On bit problems 1218 of 1632 final calls repeated an old point and only 8 improved."
    )
    rng = Random(29041)
    for turn in range(4):
        fresh = []

        def attempt(p, name):
            if p in archive or p in rejected or max(map(len, p)) > 220:
                return
            try:
                v = mark(batch, batch.play(p), base)
            except (ValueError, KeyError, TypeError, IndexError, OverflowError) as e:
                rejected[p] = str(e)[:40]
                return
            archive[p] = dict(program=p, origin=name, **v)
            fresh.append(p)

        for j, direction in enumerate(
            (
                "Prioritize signs and learn from reward differences.",
                "Try a different general algorithm.",
                "Seek a simpler rule that challenges earlier programs.",
            )
        ):
            key = "c%d%d" % (turn, j)
            prompt = (
                """Output ONLY one plain Python function def cell(x,y,a,b,t,i): returning THREE INTEGER EXPRESSIONS as a tuple, new_a, new_b, query. Invent your online state update and action. This cell runs independently for each coordinate i. x is the latest coordinate in [-1000,1000]. y is latest scalar reward, higher is better, often negative. a,b are YOUR two private integer registers initially zero. t = 0..16. First 14 points are provided and cannot be read again. After each of t=13,14,15,16 your proposed query coordinate will be tested. Aim to beat the best observed reward on continuous, binary (sign only), and nearest row tasks. Use feedback. Repeating a point wastes budget. Formula language: ONLY simple assignments and one return. Use + - * // % abs min max comparisons and inline conditional (u if condition else v). Integers saturate at +/-1000000. Query clipped to [-1000,1000]. No lists, if statements, floats, imports or powers. Keep formulas short. """
                + direction
                + " Results [net wins vs local,far,prior,new points]: "
                + feedback
            )
            src = request(
                folder, book, key, prompt, 29820 + turn * 10 + j, 210, 0.21 + 0.18 * j
            )
            try:
                p = inline(src)
            except Exception as e:
                print(key, "invalid", str(e)[:55], flush=True)
                continue
            attempt(p, key)
            print(key, p, archive.get(p, {}).get("summary"), flush=True)
        if not archive:
            continue

        def order():
            seen = set()
            good = []
            for p in sorted(
                archive,
                key=lambda p: (
                    -archive[p]["worst"],
                    -archive[p]["quality"],
                    sum(map(len, p)),
                    p,
                ),
            ):
                sig = archive[p]["trajectory"]
                if sig in seen:
                    continue
                good.append(p)
                seen.add(sig)
            return good

        parents = order()[:6]
        # Every donated subtree is taken from actual working programs. No human seeds.
        pool = sorted(
            {
                ast.unparse(n)
                for p in archive
                for s in p
                for n in ast.walk(unpack(s))
                if isinstance(n, ast.expr)
                and not (isinstance(n, ast.Name) and n.id not in REGS)
            }
        )
        for _ in range(500):
            if len(fresh) >= 16:
                break
            attempt(mutate(rng, pool, parents), "splice" + str(turn))
        front = order()
        champion = front[0]
        rec = archive[champion]
        summary = dict(
            cycle=turn,
            added=len(fresh),
            expressions=len(pool),
            valid=len(archive),
            different=len(front),
            leader=rec,
        )
        report.append(summary)
        print("leader", summary, flush=True)
        feedback = (
            json.dumps({k: rec[k] for k in ("summary", "program")})
            + " distinct query paths "
            + str(len(front))
            + " out of "
            + str(len(archive))
        )
        if len(report) > 1 and rec == report[-2]["leader"]:
            feedback += " Stagnation. Invent independent operations."
    if not report:
        raise ValueError("no working expression")
    put(ROOT29 / "cells.json", book)
    put(
        ROOT29 / "population.json",
        dict(
            rounds=report,
            archive=list(archive.values()),
            invalid=len(rejected),
            training=len(batch.rows),
        ),
    )


if __name__ == "__main__":
    evolve_cells(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
