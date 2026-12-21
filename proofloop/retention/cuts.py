"""Infer memory cuts, and compile SAT counterexamples back into executable tests."""

from .adjudicate import *
import z3 as z


def symbolic(program, X, Y, A, B, T, I):
    env = dict(zip(REGS, (X, Y, A, B, T, I)))

    def term(s):
        if isinstance(s, ast.Name):
            return env[s.id]
        if isinstance(s, ast.Constant) and type(s.value) is int:
            return z.IntVal(s.value)
        if isinstance(s, ast.IfExp):
            return z.If(term(s.test) != 0, term(s.body), term(s.orelse))
        if isinstance(s, ast.BinOp) and isinstance(s.op, (ast.Add, ast.Sub)):
            r = OPS[type(s.op)](term(s.left), term(s.right))
            return z.If(r > CAP, CAP, z.If(r < -CAP, -CAP, r))
        if isinstance(s, ast.Compare) and len(s.ops) == 1:
            return z.If(OPS[type(s.ops[0])](term(s.left), term(s.comparators[0])), 1, 0)
        raise ValueError("no certified translation")

    return tuple(term(unpack(s)) for s in program)


def certify(program):
    # Enumerate possible pair orderings for every input used in a learned guard.
    names = set()
    for expr in program:
        for c in ast.walk(unpack(expr)):
            if isinstance(c, ast.Compare):
                names.update(n.id for n in ast.walk(c) if isinstance(n, ast.Name))
    candidates = sorted(names.intersection(["x", "y"]))
    if not candidates:
        raise ValueError("no packet dependency in guard")
    a, b, c, d, u, v, w, h, t, i = z.Ints("a b c d u v w h t i")

    def end(A, B):
        e, f, _ = symbolic(program, u, v, A, B, t, i)
        return symbolic(program, w, h, e, f, t + 1, i)

    left, right = end(a, b), end(c, d)
    laws = {}
    for name in candidates:
        p, q = (u, w) if name == "x" else (v, h)
        row = {}
        for op, cond in [("lt", p < q), ("eq", p == q), ("gt", p > q)]:
            S = z.Solver()
            S.add(*[z.And(m >= -CAP, m <= CAP) for m in (a, b, c, d, v, h)])
            S.add(u >= -1000, u <= 1000, w >= -1000, w <= 1000, t >= 0, i >= 0, cond)
            S.add(z.Or(*(l != r for l, r in zip(left, right))))
            status = S.check()
            if status == z.unknown:
                raise RuntimeError(S.reason_unknown())
            row[op] = status == z.unsat
            if status == z.sat:
                # Concrete falsification on the independent NumPy interpreter.
                M = S.model()

                def number(expr):
                    return M.eval(expr, model_completion=True).as_long()

                def checkpair(A, B, goal):
                    A, B = number(A), number(B)
                    for j, (x, y) in enumerate([(u, v), (w, h)]):
                        A, B, Q = eval_packet(
                            program,
                            np.array([number(x)]),
                            number(y),
                            A,
                            B,
                            number(t) + j,
                            number(i),
                        )
                    r = [int(k[0]) for k in (A, B, Q)]
                    if r != list(map(number, goal)):
                        raise ValueError("compiler mismatch")
                    return r

                if checkpair(a, b, left) == checkpair(c, d, right):
                    raise ValueError("lost witness")
        laws[name] = row
    return laws


def trim(prefix, rules):
    # Only the shared scalar is available to this compressor. Leave the entire
    # sequence intact if no proof was obtained or a bound fails.
    if any(abs(v) > CAP for v in prefix):
        return []
    for j in range(len(prefix) - 2, -1, -1):
        p, q = prefix[j : j + 2]
        if rules.get("y", {}).get("lt" if p < q else "gt" if p > q else "eq"):
            return list(range(j))
    return []


if __name__ == "__main__":
    p = read(ROOT29 / "choice.json")["selected"]
    result = certify(p)
    print(result)
    put(ROOT29 / "cuts.json", dict(program=p, rules=result))
