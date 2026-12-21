"""Enumerate border-preserving trades with additive per-symbol projection costs.

Inputs are three flattened Latin squares with symbols 0..n-1. Bits r*n+c
encode cells. A cutoff raises a separate exception, never a negative answer.
No problem-specific inputs or network access.
"""

from math import isqrt
from itertools import combinations


class Incomplete(RuntimeError):
    pass


def check(squares):
    if len(squares) != 3:
        raise ValueError("expected three squares")
    n = isqrt(len(squares[0]))
    if not n or n > 10:
        raise ValueError("supported orders 1 to 10")
    wanted = set(range(n))
    for q in squares:
        if len(q) != n * n:
            raise ValueError("shape")
        for i in range(n):
            if set(q[i * n : i * n + n]) != wanted or set(q[i::n]) != wanted:
                raise ValueError("not Latin")
    return n


def score(squares):
    return sum(len(set(zip(a, b))) for a, b in combinations(squares, 2))


def arrangements(q, a, b, n, symbol, mask):
    """Exactly one position per row and column, retaining both designated borders."""

    def fill(row, free, used, x, y):
        if row == n:
            yield 2 * n - x.bit_count() - y.bit_count(), used
            return
        choices = free & mask[row]
        if row == 0:
            choices &= 1 << q.index(symbol)
        elif q[n * row] == symbol:
            choices &= 1
        else:
            choices &= ~1
        while choices:
            bit = choices & -choices
            choices -= bit
            pos = n * row + bit.bit_length() - 1
            yield from fill(
                row + 1,
                free ^ bit,
                used | (1 << pos),
                x | (1 << a[pos]),
                y | (1 << b[pos]),
            )

    return sorted(fill(0, (1 << n) - 1, 0, 0, 0))


def trades(squares, axis, symbols, minimum_gain=1, limit=200000):
    n = check(squares)
    q, a, b = (squares[(axis + i) % 3] for i in range(3))
    symbols = sorted(set(symbols))
    if axis not in range(3) or not symbols or not set(symbols) <= set(q):
        raise ValueError("domain")
    masks = [sum(1 << j for j in range(n) if q[n * i + j] in symbols) for i in range(n)]
    cost = -minimum_gain
    groups = []
    for u in symbols:
        selected = [i for i, v in enumerate(q) if v == u]
        cost += 2 * n - len({a[i] for i in selected}) - len({b[i] for i in selected})
        opts = arrangements(q, a, b, n, u, masks)
        groups.append((sum(v <= opts[0][0] + 1 for v, _ in opts), u, opts))
    groups.sort()
    values = list(q)
    count = 0

    def dfs(depth, occupied, remain):
        nonlocal count
        if depth == len(groups):
            if tuple(q) != tuple(values):
                result = list(squares)
                result[axis] = tuple(values)
                check(result)
                if score(result) - score(squares) < minimum_gain:
                    raise RuntimeError("cost inconsistency")
                yield tuple(result)
            return
        # Minima ignore future conflicts and can only underestimate their cost.
        allowance = remain
        for _, _, opts in groups[depth + 1 :]:
            fee = next((c for c, bits in opts if not occupied & bits), None)
            if fee is None:
                return
            allowance -= fee
        _, u, options = groups[depth]
        for fee, bits in options:
            if fee > allowance:
                break
            if bits & occupied:
                continue
            count += 1
            if count > limit:
                raise Incomplete("node budget exhausted")
            left = bits
            while left:
                bit = left & -left
                values[bit.bit_length() - 1] = u
                left -= bit
            yield from dfs(depth + 1, occupied | bits, remain - fee)

    yield from dfs(0, 0, cost)
