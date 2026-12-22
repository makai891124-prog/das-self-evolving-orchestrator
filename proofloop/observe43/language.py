"""Synthesize scalar observations of raw arrays. No code execution, task IDs or unobserved answers."""

from .ask import *
import re

UNARY = (
    "mean",
    "sd",
    "low",
    "high",
    "first",
    "last",
    "median",
    "span",
    "T",
    "rank",
    "diff",
    "sort",
    "abs",
    "sign",
    "center",
    "norm",
    "flip",
    "square",
)
BINARY = ("mul", "add", "sub", "by")
OPS = {k: 1 for k in UNARY} | {k: 2 for k in BINARY}


@lru_cache(None)
def parse43(text):
    if len(text) > 240:
        raise ValueError("length")
    body = ast.parse(text, mode="eval").body

    def inner(a, d):
        if d > 8:
            raise ValueError("depth")
        if isinstance(a, ast.Name) and a.id in ("X", "y"):
            return a.id
        if type(a) != ast.Call or type(a.func) != ast.Name or a.keywords:
            raise ValueError("not in language")
        key = a.func.id
        if len(a.args) != OPS.get(key, 0) or not a.args:
            raise ValueError("arity")
        return (key, *(inner(s, d + 1) for s in a.args))

    return inner(body, 0)


def show(t):
    return t if type(t) == str else t[0] + "(" + ",".join(show(v) for v in t[1:]) + ")"


def calculate(op, a, b=None):
    if op == "T":
        return a.T
    if op == "abs":
        return np.abs(a)
    if op == "sign":
        return np.sign(a)
    if op == "flip":
        return a[::-1]
    if op == "square":
        return a * a
    if op == "rank":
        return (
            np.argsort(np.argsort(a, axis=0, kind="stable"), axis=0, kind="stable")
            * 1.0
        )
    if op == "diff":
        return np.diff(a, axis=0, prepend=a[:1])
    if op == "sort":
        return np.sort(a, axis=0)
    if op == "by":
        if a.shape[0] != b.shape[0] or b.shape[1] != 1:
            raise ValueError("index")
        return a[np.argsort(b[:, 0], kind="stable")]
    if op in ("add", "sub", "mul"):
        if a.shape != b.shape and not (
            a.shape[0] == b.shape[0]
            or a.shape[1] == b.shape[1]
            or a.size == 1
            or b.size == 1
        ):
            raise ValueError("shape")
        return {"add": np.add, "sub": np.subtract, "mul": np.multiply}[op](a, b)
    if op == "first":
        return a[:1]
    if op == "last":
        return a[-1:]
    if op == "center":
        return a - a.mean(axis=0, keepdims=True)
    if op == "norm":
        return a / np.maximum(1e-10, np.abs(a).max(axis=0, keepdims=True))
    return {
        "sd": np.std,
        "mean": np.mean,
        "high": np.max,
        "low": np.min,
        "span": np.ptp,
        "median": np.median,
    }[op](a, axis=0, keepdims=True)


def arrays(history):
    return (
        np.array([x for y, x in history], dtype=float),
        np.array([[y] for y, x in history], dtype=float),
    )


def observe(progs, X, y):
    cache = {"X": X, "y": y}

    def ev(t):
        if t not in cache:
            z = calculate(t[0], *(ev(s) for s in t[1:]))
            cache[t] = np.clip(z, -1e12, 1e12)
        return cache[t]

    values = []
    for prog in progs:
        try:
            z = ev(parse43(prog))
            v = float(np.mean(z))
            if not np.isfinite(v):
                raise ValueError("nonfinite")
            values.append(round(v, 6))
        except (ValueError, SyntaxError, IndexError, TypeError):
            values.append(None)
    return values


def conflicts(rows):
    lookup = {tuple(r["idx"]): i for i, r in enumerate(rows)}
    pairs = []
    for cert in read(SRC / "conflict42.json")["first"][0]["cases"]:
        t, k, i, p, u = cert["key"]
        b, o, m = map(int, k.split("_"))

        def index(j):
            return lookup[0, t, b, i, j, o, m, 0]

        a, d = index(cert["change"][0]), index(cert["stay"][0])
        assert rows[a]["progress"] == rows[d]["progress"] == u
        assert rows[a]["p"] == rows[d]["p"] == p
        assert rows[a]["diagonal"][4 - p] == 1 and rows[d]["diagonal"][4 - p] == -1
        pairs.append((a, d))
    assert len(pairs) == 45
    return pairs


def suggest(folder, live):
    data = [r for r in cases(folder) if not r["idx"][0]]
    pairs = conflicts(data)
    sample = [arrays(data[i]["raw"]) for a, b in pairs for i in (a, b)]
    advisor = read(HERE / "advice.json")
    bank = {} if live else read(HERE / "sources.json")
    outputs = []
    for i in range(6):
        context = advisor["critic" + str(i % 3)]["answer"][:134]
        earlier = outputs[-2:]
        prompt = (
            facts()
            + " "
            + context
            + " Evolve one expression on raw X and y to predict whether switching helps. X has time rows and coordinate columns. y is a time-by-one column. Use function syntax only. Unary functions mean,sd,low,high,first,last,median,span reduce rows per column. T transposes. center,rank,norm,sort,diff operate down columns. abs,square,sign are elementwise. Binary sub,add,mul broadcast. by(X,y) sorts X rows in ascending y order. Final automatic mean reduces to a scalar. Aim for consistent signed pair differences across 45 conflicting histories. Use at most 7 nested operations. Propose a DIFFERENT expression. No explanations, no assignment, no dot notation. Prior attempts "
            + json.dumps(earlier, sort_keys=True)
        )
        reply = request(
            TRACES if live else None,
            bank,
            "program" + str(i),
            prompt,
            63085 + i,
            98,
            0.2 + 0.085 * i,
        )
        line = next(
            (
                s.strip()
                for s in reply.splitlines()
                if s.strip() and not s.strip().startswith("```")
            ),
            "",
        )
        try:
            src = show(parse43(line))
            vals = [observe([src], x, y)[0] for x, y in sample]
            if None in vals:
                raise ValueError("shape")
            ds = [cmp(a, b) for a, b in zip(vals[::2], vals[1::2])]
            info = dict(
                program=src, higher=ds.count(1), lower=ds.count(-1), equal=ds.count(0)
            )
        except (ValueError, TypeError, SyntaxError) as e:
            info = dict(rejected=line[:90], why=type(e).__name__)
        outputs.append(info)
        print(i, info, flush=True)
    put(HERE / "sources.json", bank)
    put(HERE / "generated.json", outputs)


if __name__ == "__main__":
    suggest(Path(sys.argv[1]), len(sys.argv) > 2)
