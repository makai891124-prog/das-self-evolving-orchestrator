"""Generate a data-dependent alphabet, switching operators and stress-test generators."""

from .ops import *


def challenges(src):
    tests = []
    for d in (5, 9, 17):
        for t in range(12):
            x = interpret(decode(src, "challenge"), d, t)
            if type(x) != list or len(x) != 4:
                raise ValueError("need four vectors")
            if any(
                type(row) != list
                or len(row) != d
                or any(type(v) != int or abs(v) > 1000 for v in row)
                for row in x
            ):
                raise ValueError("wrong size or bounds")
            tests.append(
                (
                    [[1000 if y >= 0 else -1000 for y in row] for row in x[:3]]
                    + [x[-1]],
                    t,
                )
            )
    return tests


def disrupt(src, ops):
    tests = challenges(src)
    samples = Counter()
    for (b, u, v, r), t in tests:
        out = [tuple(x >= 0 for x in transform(op, b, u, v, r, t)) for op in ops]
        samples.update(
            n=1,
            unique=len(set(out)),
            fixed=sum(a == tuple(x >= 0 for x in b) for a in out),
        )
    return dict(samples)


def invent(live):
    bank = {} if live else read(HOME40 / "sources.json")
    log = {}
    ops = []
    suite = list(sample40())
    info = read(HOME40 / "advice.json")
    for j in range(8):
        for kind in ["op", "clock"] if j % 2 == 0 else ["op", "challenge"]:
            key = kind + str(j)
            history = [
                (bank[k]["text"][:230], v) for k, v in log.items() if k.startswith(kind)
            ][-2:]
            specs = {
                "op": "Make a NEW primitive function def op(b,u,v,r,t): for our operation language, returning one list of integers. b is best vector, u good, v last point, r uniform random integers, all equal length d=4..192, all values in [-1000,1000]. t=0..30 is query number. Output integer vector length d. Binary entries are +/-1000 based on sign, continuous ones are clipped. Beat an operator making one random bit change or adding uniform noise at scale 200 on continuous. Improve local net wins and win_new (gain using impossible actions), reduce fallback (duplicates). Invent different edit patterns. "
                + [
                    "",
                    "Try a deterministic sparse transformation.",
                    "Try a primitive useful on continuous inputs too.",
                    "Make use of coordinate position and time.",
                    "Try avoiding repeated proposals.",
                    "Focus on highly localized change.",
                    "React to agreement of inputs.",
                    "Use what worked but break stagnation.",
                ][j],
                "clock": "Invent def clock(Y,t): return one integer 0 or 1 to switch between two operations over time, using previous loss ranks Y (0 best, most recent last, length >=18) and current time t. Try to switch differently depending on progress.",
                "challenge": "Invent a counterexample generator def challenge(d,t): return a list [b,u,v,r] of FOUR length-d integer lists; entries of b,u,v are -1000 or 1000, r entries in [-1000,1000]. Time t from 0 to 11. Try to expose two operators stuck or equal. Operators: "
                + str(ops[-2:])[:420],
            }
            hint = info[
                "critic"
                + str(
                    2
                    if kind == "clock"
                    else 1 if kind == "challenge" else (3 if j % 3 == 2 else 0)
                )
            ]["answer"][:140]
            msg = (
                facts40()
                + " "
                + hint
                + " "
                + specs[kind]
                + " Previous suggestions and measured results: "
                + json.dumps(history, sort_keys=True)
                + ". Write one short simple Python function. Use list comprehensions, if, variables, indexing, len, sum, min, max, abs, range, + - * // % only. No .index(), random(), imports, annotations, float or explanations. Under six lines."
            )
            x = request(
                LIVE40 if live else None,
                bank,
                key,
                msg,
                451120 + 7 * j + len(log),
                174,
                0.22 + 0.08 * j,
            )
            try:
                src = ast.unparse(decode(x, kind))
                if kind == "op":
                    res = assess(dict(left=[src]), suite)
                    if src not in ops:
                        ops.append(src)
                elif kind == "challenge":
                    res = disrupt(src, ops)
                else:
                    mask = [
                        bool(signal(src, b, t))
                        for row, b, seed, local, v in suite
                        for t in range(8)
                    ]
                    res = dict(
                        true=sum(mask),
                        total=len(mask),
                        switches=sum(a != b for a, b in zip(mask, mask[1:])),
                    )
            except Exception as ex:
                res = dict(error=type(ex).__name__ + " " + str(ex)[:64])
            log[key] = res
            print(key, x[:170], res, flush=True)
    put(HOME40 / "sources.json", bank)
    put(HOME40 / "feedback.json", log)


if __name__ == "__main__":
    invent(len(sys.argv) > 1)
