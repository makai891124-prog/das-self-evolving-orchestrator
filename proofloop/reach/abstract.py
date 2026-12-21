"""Outer approximations of possible future emissions for the bounded integer DSL.

Analyse only normal executions. Unknown syntax or possible arithmetic faults
prevent certification. No future table, cost, reward, or route length is read.
"""

import ast
from functools import lru_cache
from itertools import product
from ..horizon import events as e


class Unsupported(Exception):
    pass


LIMIT = 10**9


def bounded(lo, hi):
    if not -LIMIT <= lo <= hi <= LIMIT:
        raise Unsupported("overflow")
    return lo, hi


def number(n, env):
    if isinstance(n, ast.Name):
        return env[n.id]
    if isinstance(n, ast.Constant) and type(n.value) == int:
        return bounded(n.value, n.value)
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        a, b = number(n.operand, env)
        return -b, -a
    if isinstance(n, ast.BinOp):
        a, b = number(n.left, env)
        c, d = number(n.right, env)
        if isinstance(n.op, ast.Add):
            return bounded(a + c, b + d)
        if isinstance(n.op, ast.Sub):
            return bounded(a - d, b - c)
        if isinstance(n.op, ast.Mult):
            q = [a * c, a * d, b * c, b * d]
            return bounded(min(q), max(q))
        if isinstance(n.op, ast.Mod) and c == d and c > 0:
            return (a % c, a % c) if a == b else (0, c - 1)
        if isinstance(n.op, ast.FloorDiv) and c == d and c > 0:
            return bounded(a // c, b // d)
    if (
        isinstance(n, ast.Call)
        and isinstance(n.func, ast.Name)
        and n.func.id == "abs"
        and len(n.args) == 1
        and not n.keywords
    ):
        a, b = number(n.args[0], env)
        return (0 if a <= 0 <= b else min(abs(a), abs(b)), max(abs(a), abs(b)))
    raise Unsupported("numeric")


def condition(n, env):
    if isinstance(n, ast.BoolOp):
        both = isinstance(n.op, ast.And)
        options = {both}
        for child in n.values:
            if both not in options:
                break
            options = (options - {both}) | condition(child, env)
        return options
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
        return {not v for v in condition(n.operand, env)}
    if isinstance(n, ast.Compare) and len(n.ops) == 1:
        a, b = number(n.left, env)
        c, d = number(n.comparators[0], env)
        op = n.ops[0]
        if isinstance(op, (ast.Gt, ast.GtE)):
            a, b, c, d = c, d, a, b
        if isinstance(op, (ast.Lt, ast.Gt)):
            return {a < d, b < c}
        if isinstance(op, (ast.LtE, ast.GtE)):
            return {a <= d, b <= c}
        if isinstance(op, (ast.Eq, ast.NotEq)):
            values = {max(a, c) <= min(b, d), a == b == c == d}
            return {not v for v in values} if isinstance(op, ast.NotEq) else values
    raise Unsupported("condition")


def outputs(nodes, env):
    if not nodes:
        raise Unsupported("no return")
    head, *tail = nodes
    if isinstance(head, ast.If):
        possible = condition(head.test, env)
        return set.union(
            *(outputs((head.body if c else head.orelse) + tail, env) for c in possible)
        )
    if isinstance(head, ast.Return):
        v = head.value
        if isinstance(v, ast.IfExp):
            return set.union(
                *(
                    outputs([ast.Return(v.body if c else v.orelse)], env)
                    for c in condition(v.test, env)
                )
            )
        lo, hi = number(v, env)
        if lo < -1 or hi > 6:
            raise Unsupported("emission")
        return set(range(lo, hi + 1))
    raise Unsupported("statement")


@lru_cache(180000)
def possible(source, box):
    try:
        f = e.compile_rule(source)
        env = dict(zip([a.arg for a in f.args.args], box, strict=True))
        if len(list(ast.walk(f))) > 240:
            raise Unsupported("size")
        return tuple(sorted(outputs(f.body, env)))
    except (KeyError, ValueError, Unsupported, SyntaxError):
        return None


def extend(emissions):
    if emissions is None:
        return tuple(range(7))
    return tuple(sorted(set(max(0, v) for v in emissions)))


@lru_cache(160000)
def future(source, closed, state, t, d, k):
    # At the next decision the four counters are fixed. Later they can
    # only increase. The control may terminate even when the counters don't.
    if closed:
        return ((0,), (0,))
    now = tuple((v, v) for v in state) + ((t, t), (d, d + 1), (k, k))
    first = possible(source, now)
    if first == (-1,):
        return ((0,), (0,))
    # A missing channel stays blank at every later decision.
    later = tuple((v, LIMIT) for v in state) + ((t + 1, LIMIT), (d, LIMIT), (k, k))
    tail = possible(source, later)
    if first is None or -1 in first:
        tail = None if tail is None else tail + (-1,)
    return extend(first), extend(tail)


@lru_cache(8192)
def blank_future(source, closed, t, d, k):
    if closed:
        return ((0,), (0,))
    z = ((0, 0),) * 4
    first = possible(source, z + ((t, t), (d, d + 1), (k, k)))
    if first == (-1,):
        return ((0,), (0,))
    tail = possible(source, z + ((t + 1, LIMIT), (d, LIMIT), (k, k)))
    if first is None or -1 in first:
        tail = None if tail is None else tail + (-1,)
    return extend(first), extend(tail)


def states(route, s, k):
    v = (0, 0, 0, 0)
    left = e.act(route, s, k)
    right = e.act(route, s, k, blank=True)
    for t, (m, b) in enumerate(zip(left, right), 1):
        _, d, i, done, obs, base = m
        v = tuple(x + y for x, y in zip(v, (obs.x, obs.y, obs.a, obs.b)))
        yield (i, b[2], done, b[3], v, t, d, obs, base, b[4])


def envelope(s, k, state):
    _, _, a, b, v, t, d, *_ = state
    m = future(s, a, v, t, d, k)
    z = blank_future(s, b, t, d, k)
    return tuple(zip(m, z))
