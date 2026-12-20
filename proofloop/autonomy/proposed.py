"""Reviewed fragments harvested from local model outputs. No runtime code loading."""


def matrix(r, s):
    return [[(i + 1) * s + (j + 1) for j in range(s)] for i in range(r)]


def sum_check(A, r, s):
    row_sums = [sum(row) for row in A]
    column_sums = [sum((A[i][j] for i in range(r))) for j in range(s)]
    if len(set(row_sums)) != r:
        return False
    if len(set(column_sums)) != s:
        return False
    all_sums = row_sums + column_sums
    if len(set(all_sums)) != r + s:
        return False
    return True


def valid(A):
    n = len(A) * len(A[0])
    labels = set(range(1, n + 1))
    if set((A[i][j] for i in range(len(A)) for j in range(len(A[0])))) != labels:
        return False
    row_sums = set((sum(A[i]) for i in range(len(A))))
    col_sums = set((sum((A[i][j] for i in range(len(A)))) for j in range(len(A[0]))))
    if len(row_sums) != len(A) or len(col_sums) != len(A[0]):
        return False
    return True


MOVES = [(-1, 0), (1, 0), (0, -1), (0, 1)]
SQUARE = """T = {i**2 % m for i in range(m)}
accept = z in T
verify = all(test(i**2) for i in range(m))"""
