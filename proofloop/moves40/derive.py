"""Infer short edit descriptions from successful queries, then request executable variants."""

from .invent import *
from fractions import Fraction


def mine(dev):
    counts = {}
    for r, start, seed, near, base in dev:
        for method in ("near", "random"):
            full, _ = extend(r, start, method, seed)
            for t, rv in enumerate(seeds(len(start[0][1]), seed, 54 - len(start))):
                h = len(start) + t
                startval, b = min(full[:h], key=lambda a: a[0])
                score, x = full[h]
                B = rankvec(b)
                X = rankvec(x)
                ids = [i for i in range(len(x)) if B[i] != X[i]]
                if not ids:
                    continue
                # Learn one shared affine relation on the edited cells if possible.
                codes = []
                for i in ids:
                    w = X[i]
                    for name, z in (
                        ("offset", w - B[i]),
                        ("constant", w),
                        ("scale", Fraction(w, B[i]) if B[i] else None),
                        (
                            "noise",
                            (
                                Fraction(w - B[i], rv[i]).limit_denominator(16)
                                if rv[i]
                                else None
                            ),
                        ),
                    ):
                        if z is not None:
                            codes.append((name, z))

                def err(model):
                    name, z = model
                    z = float(z)
                    return sum(
                        abs(
                            max(
                                -1000,
                                min(
                                    1000,
                                    dict(
                                        offset=B[i] + z,
                                        constant=z,
                                        scale=B[i] * z,
                                        noise=B[i] + z * rv[i],
                                    )[name],
                                ),
                            )
                            - X[i]
                        )
                        > 1.01
                        for i in ids
                    )

                top = Counter(codes).most_common(6)
                a = min(
                    (v for v, c in top), key=lambda m: (err(m), len(str(m[1])), str(m))
                )
                if err(a):
                    continue
                shape = "all" if len(ids) == len(X) else str(len(ids))
                code = f"{shape} cells {a[0]} {a[1]}"
                d = counts.setdefault(code, Counter())
                d.update(n=1, wins=int(score < startval - 1e-9))
                d[method] += 1
    return dict(sorted(counts.items(), key=lambda a: -a[1]["wins"])[:8])


def canonical(x):
    # Repair function names, never run untrusted code as Python.
    t = x.replace("\r", "").strip()
    if "```" in t:
        t = t.split("```")[1].removeprefix("python").strip()
    tree = ast.parse(t)
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        raise ValueError("expected one definition")
    node = tree.body[0]
    names = [v.arg for v in node.args.args]
    if len(set(names)) != len(names) or not set(names) <= set("buvrt"):
        raise ValueError("unknown inputs")
    node.name = "op"
    node.args.args = [ast.arg(arg=k) for k in "buvrt"]
    return ast.unparse(decode(ast.unparse(node), "op"))


def pivot(live):
    dev = list(sample40())
    stats = mine(dev)
    print(stats, flush=True)
    put(HOME40 / "motifs.json", stats)
    book = read(HOME40 / "sources.json")
    log = read(HOME40 / "feedback.json")
    tried = {}

    def test(k, x):
        try:
            s = canonical(x)
            d = assess(dict(left=[s]), dev)
            tried[k] = dict(src=s, **d)
        except Exception as e:
            tried[k] = dict(error=type(e).__name__ + " " + str(e)[:45])
        print(k, str(tried[k])[:480], flush=True)

    for key, x in book.items():
        if key.startswith("op"):
            test(key, x["text"])
    bank = {} if live else read(HOME40 / "second.json")
    for j in range(8):
        key = "new" + str(j)
        motif = list(stats)[j % min(2, len(stats))]
        old = [
            v.get("summary", v.get("error"))
            for k, v in tried.items()
            if k.startswith("new")
        ]
        prompt = (
            "Design a tiny reusable search operation. The previous search collapsed to "
            + str(
                len(
                    {
                        v["trace"]
                        for k, v in log.items()
                        if k.startswith("op") and "trace" in v
                    }
                )
            )
            + " successful program behaviors. From paid traces the machine inferred this edit rule: "
            + motif
            + ". scale means multiply the CURRENT cell. noise means add that fraction of r. Invent your own schedule of indices, times or magnitudes. Avoid duplicates over 20 steps. "
            + [
                "Simple and deterministic.",
                "Try a different scale from the empirical one.",
                "Choose cell positions from time to avoid revisiting them.",
                "Try another shape.",
                "Combine rare and frequent changes.",
                "Use time to vary scale.",
                "Pay attention to selective sign changes.",
                "Invent another operator.",
            ][j]
            + " Last receipts "
            + json.dumps(old[-2:], sort_keys=True)
            + ". Write ONLY def op(b,u,v,r,t): returning a list of integers same length as b. b best-so-far vector, u second, v previous query, r random integer vector, all length d>=3 entries [-1000,1000]. t time from zero. Use b as starting point. Only integer arithmetic, list comprehensions, if, range, len, min max, //, %, abs. Under four lines. Do not use .index or mutate b. No floats."
        )
        x = request(
            LIVE40 if live else None,
            bank,
            key,
            prompt,
            457890 + j,
            155,
            0.14 + 0.07 * j,
        )
        test(key, x)
    put(HOME40 / "second.json", bank)
    put(HOME40 / "pool.json", tried)


if __name__ == "__main__":
    pivot(len(sys.argv) > 1)
