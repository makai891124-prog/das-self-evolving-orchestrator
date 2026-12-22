"""Compact full-problem encoding. Optional python-sat dependency, no fixed square."""

from itertools import combinations, product
import json, sys, time
from threading import Timer

FIRST = ("0123456789", "0214367895", "0341275968")
N = range(10)


def cell(s, i, j, a):
    return 1 + 1000 * s + 100 * i + 10 * j + a


def row(t, a, b, i):
    return 3001 + 1000 * t + 100 * a + 10 * b + i


def only(L):
    yield L
    for a, b in combinations(L, 2):
        yield [-a, -b]


def clauses():
    for s in range(3):
        for i, j in product(N, repeat=2):
            yield from only([cell(s, i, j, k) for k in N])
            yield from only([cell(s, i, k, j) for k in N])
            yield from only([cell(s, k, i, j) for k in N])
        for i in N:
            yield [cell(s, 0, i, i)]
            yield [cell(s, i, 0, int(FIRST[s][i]))]
    for t, (s, u) in enumerate(combinations(range(3), 2)):
        for a, b in product(N, repeat=2):
            yield from only([row(t, a, b, i) for i in N])
            # Two symbols determine a unique row. Pairs within each row
            # cannot repeat since even their first component is injective.
            for i, j in product(N, repeat=2):
                yield [-cell(s, i, j, a), -cell(u, i, j, b), row(t, a, b, i)]
            # Redundant Latin property of the row-index table.
            yield from only([row(t, a, i, b) for i in N])
            yield from only([row(t, i, a, b) for i in N])


def validate(squares):
    assert len(squares) == 3
    for m, x in enumerate(squares):
        assert len(x) == 100 and x[:10] == FIRST[0] and x[::10] == FIRST[m]
        for i in N:
            assert set(x[10 * i : 10 * i + 10]) == set(x[i::10]) == set(FIRST[0])
    assert all(len(set(zip(x, y))) == 100 for x, y in combinations(squares, 2))


def run(name, seconds):
    from pysat.solvers import Solver

    start = time.perf_counter()
    with Solver(name=name, bootstrap_with=clauses()) as solver:
        timer = Timer(seconds, solver.interrupt)
        timer.start()
        try:
            sat = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        result = dict(
            engine=name,
            sat=sat,
            elapsed=round(time.perf_counter() - start, 3),
            seconds=seconds,
            stats=solver.accum_stats(),
        )
        if sat:
            positive = set(solver.get_model())
            squares = [
                "".join(
                    str(a)
                    for i, j, a in product(N, repeat=3)
                    if cell(s, i, j, a) in positive
                )
                for s in range(3)
            ]
            validate(squares)
            result["witness"] = squares
        return result


if __name__ == "__main__":
    print(json.dumps(run(sys.argv[1], int(sys.argv[2]))))
