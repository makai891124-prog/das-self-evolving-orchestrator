"""Inductive proposals are untrusted. Recheck initiation queries and preservation symbolically."""

import ast, operator, z3
from functools import lru_cache
from pathlib import Path
from ..renew_paths import LIMIT, e, DESIGNS, PRIOR, MUTANT, read, put

HERE = Path(__file__).resolve().parent
NAMES = ("x", "y", "a", "b", "t", "d", "k")
SOURCES = list(dict.fromkeys([s for s, _, _ in DESIGNS] + [PRIOR[1], MUTANT]))
OPS = {
    ast.Add: operator.add,
    ast.Mult: operator.mul,
    ast.Sub: operator.sub,
    ast.Eq: operator.eq,
    ast.NotEq: operator.ne,
    ast.Gt: operator.gt,
    ast.Lt: operator.lt,
    ast.GtE: operator.ge,
    ast.LtE: operator.le,
    ast.Mod: operator.mod,
}


def term(node, env):
    if isinstance(node, ast.Name) and node.id in NAMES:
        return env[node.id]
    if (
        isinstance(node, ast.Constant)
        and type(node.value) == int
        and abs(node.value) <= LIMIT
    ):
        return z3.IntVal(node.value)
    if isinstance(node, ast.UnaryOp):
        sub = term(node.operand, env)
        if isinstance(node.op, ast.USub):
            return -sub
        if isinstance(node.op, ast.Not):
            return z3.Not(sub)
    if isinstance(node, ast.BinOp) and type(node.op) in OPS:
        if isinstance(node.op, ast.Mod) and (
            not isinstance(node.right, ast.Constant)
            or type(node.right.value) != int
            or node.right.value <= 0
        ):
            raise ValueError("mod")
        return OPS[type(node.op)](term(node.left, env), term(node.right, env))
    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "abs"
        and len(node.args) == 1
        and not node.keywords
    ):
        x = term(node.args[0], env)
        return z3.If(x < 0, -x, x)
    if (
        isinstance(node, ast.Compare)
        and len(node.ops) == 1
        and type(node.ops[0]) in OPS
    ):
        u, v = term(node.left, env), term(node.comparators[0], env)
        if not z3.is_int(u) or not z3.is_int(v):
            raise ValueError("compare")
        return OPS[type(node.ops[0])](u, v)
    if isinstance(node, ast.BoolOp):
        return (z3.And if isinstance(node.op, ast.And) else z3.Or)(
            *[term(x, env) for x in node.values]
        )
    if isinstance(node, ast.IfExp):
        return z3.If(term(node.test, env), term(node.body, env), term(node.orelse, env))
    raise ValueError("syntax")


def parsed(expr):
    if len(expr) > 180:
        raise ValueError("length")
    root = ast.parse(expr, mode="eval").body
    if len(list(ast.walk(root))) > 65:
        raise ValueError("size")
    for n in ast.walk(root):
        if not isinstance(
            n,
            (
                ast.Compare,
                ast.BoolOp,
                ast.Name,
                ast.Load,
                ast.And,
                ast.Or,
                ast.UnaryOp,
                ast.Not,
                ast.USub,
                ast.Constant,
                ast.BinOp,
                *OPS,
            ),
        ):
            raise ValueError("guard grammar")
        if (
            isinstance(n, ast.BinOp)
            or isinstance(n, ast.UnaryOp)
            and not isinstance(n.op, ast.Not)
        ):
            if any(isinstance(a, (ast.BoolOp, ast.Compare)) for a in ast.walk(n)):
                raise ValueError("sort")
    if not z3.is_bool(term(root, dict(zip(NAMES, z3.Ints(" ".join(NAMES)))))):
        raise ValueError("predicate")
    return root


def defined(n, env):
    if isinstance(n, ast.BoolOp):
        rest = z3.BoolVal(True)
        for x in reversed(n.values):
            y = term(x, env)
            rest = z3.And(
                defined(x, env),
                z3.Implies(y if isinstance(n.op, ast.And) else z3.Not(y), rest),
            )
        return rest
    if isinstance(n, ast.IfExp):
        return z3.And(
            defined(n.test, env),
            z3.If(term(n.test, env), defined(n.body, env), defined(n.orelse, env)),
        )
    parts = [
        defined(x, env)
        for x in ast.iter_child_nodes(n)
        if isinstance(x, ast.expr) and not (isinstance(n, ast.Call) and x is n.func)
    ]
    if isinstance(n, (ast.BinOp, ast.UnaryOp, ast.Call)):
        y = term(n, env)
        if z3.is_int(y):
            parts.extend([y >= -LIMIT, y <= LIMIT])
    return z3.And(*parts)


def translate(body, env):
    # An unsupported branch is an alarm, even if unreachable during training.
    if not body:
        return z3.IntVal(7)
    stmt, *rest = body
    try:
        if isinstance(stmt, ast.Return):
            return z3.If(defined(stmt.value, env), term(stmt.value, env), 7)
        if isinstance(stmt, ast.If):
            cond = term(stmt.test, env)
            return z3.If(
                defined(stmt.test, env),
                z3.If(
                    cond,
                    translate(stmt.body + rest, env),
                    translate(stmt.orelse + rest, env),
                ),
                7,
            )
    except (ValueError, z3.Z3Exception):
        pass
    return z3.IntVal(7)


def atoms(source):
    pool = ["1 == 1", "k == 0", "t > 0"]
    for v in ast.walk(e.compile_rule(source)):
        if isinstance(v, (ast.Compare, ast.BoolOp)):
            for expr in [ast.unparse(v), "not (" + ast.unparse(v) + ")"]:
                try:
                    parsed(expr)
                except (ValueError, z3.Z3Exception):
                    continue
                pool.append(expr)
    return list(dict.fromkeys(pool))


@lru_cache(None)
def world(src, blank, constant):
    if src not in SOURCES:
        raise ValueError("unknown controller")
    x, y, a, b, t, d, k = z3.Ints("x y a b t d k")
    X, Y, A, B, D = z3.Ints("X Y A B D")
    v = [x, y, a, b, t, d, k]
    after = [X, Y, A, B, t + 1, D, k]
    scope = [k <= 6, t < LIMIT, D >= d, D <= d + 1] + [
        z3.And(u >= 0, u <= LIMIT) for u in v + after
    ]
    scope.extend(w >= z for z, w in zip(v[:4], after[:4]))
    if blank:
        scope.extend(z == 0 for z in after[:4])
    if constant:
        scope.extend([X == x, A == a])
    f = e.compile_rule(src)
    if [a.arg for a in f.args.args] != list(NAMES):
        raise ValueError("args")
    env = dict(zip(NAMES, v))
    raw = translate(f.body, dict(env, d=D))
    act = z3.If(t == 0, k, raw)
    return scope, v, after, act


@lru_cache(None)
def predicate(expr, at_next):
    x, y, a, b, t, d, k = z3.Ints("x y a b t d k")
    X, Y, A, B, D = z3.Ints("X Y A B D")
    env = dict(
        zip(NAMES, [X, Y, A, B, t + 1, D, k] if at_next else [x, y, a, b, t, d, k])
    )
    return term(parsed(expr), env)


def obligation(source, blank, pool, constant=True):
    scope, v, w, act = world(source, blank, constant)
    current = [predicate(g, False) for g in pool]
    nxt = [predicate(g, True) for g in pool]
    bad = z3.And(z3.Or(*current), act != -1, z3.Or(act != 0, z3.Not(z3.Or(*nxt))))
    solver = z3.Solver()
    solver.set(timeout=4500)
    solver.add(*scope, bad)
    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise ValueError("unresolved proof")
    m = solver.model()
    yes = [
        g for g, h in zip(pool, current) if z3.is_true(m.eval(h, model_completion=True))
    ]
    vals = [m.eval(y, model_completion=True).as_long() for y in v + w + [act]]
    return yes, vals


def eliminate(src, blank, pool, constant=True):
    active = list(dict.fromkeys(pool))
    failures = []
    while active:
        result = obligation(src, blank, active, constant)
        if result is None:
            break
        bad, values = result
        if not bad:
            raise ArithmeticError("empty counterexample")
        active = [t for t in active if t not in bad]
        failures.append([bad, values])
    return active, failures


def shrink(source, blank, pool):
    # Drop logically redundant terms without using empirical labels.
    guards = list(pool)
    scope = world(source, blank, True)[0]
    for item in sorted(pool, key=lambda g: (-len(g), g)):
        others = [predicate(t, False) for t in guards if t != item]
        s = z3.Solver()
        s.set(timeout=2000)
        s.add(*scope, predicate(item, False), z3.Not(z3.Or(*others)))
        if s.check() == z3.unsat:
            guards.remove(item)
    if guards and obligation(source, blank, guards) != None:
        raise ValueError("unverified")
    return guards
