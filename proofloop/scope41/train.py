"""Online forest of integer regression trees. All split choices use prior payoffs, never test scores."""

from .lab import *
from math import isqrt


@lru_cache(None)
def lib41():
    return read(HOME41 / "lib.json")


def inputs41(x):
    return x + [value41(s, tuple(x)) for s in lib41()["scores"]]


def induce(X, y, fields):
    # Integer sufficient statistics. Limit the number of cuts per feature by equal-mass quantiles.
    X = np.asarray(X, dtype=np.int64)
    y = np.asarray(y, dtype=np.int64)
    minimum = max(10, isqrt(len(y)) // 2)

    def build(ids, depth):
        n = len(ids)
        target = y[ids]
        s = int(target.sum())
        estimate = (s * 1000 + n // 2) // n
        if n < 2 * minimum or depth >= 7 or s == 0:
            return estimate
        best = None
        for j in fields:
            z = X[ids, j]
            keys, group = np.unique(z, return_inverse=True)
            if len(keys) < 2:
                continue
            cnt = np.bincount(group).cumsum()
            pay = np.bincount(group, weights=target).cumsum().astype(np.int64)
            cuts = (
                range(len(keys) - 1)
                if len(keys) <= 32
                else sorted(
                    set(map(int, np.searchsorted(cnt, np.arange(1, 32) * n // 32)))
                )
            )
            for q in cuts:
                a, u = int(cnt[q]), int(pay[q])
                if min(a, n - a) < minimum:
                    continue
                # Between-children sum of squares, omitting a common positive factor.
                num = (n * u - a * s) ** 2
                den = a * (n - a)
                if num and (best is None or num * best[1] > best[0] * den):
                    best = (num, den, j, int(keys[q]))
        if best is None:
            return estimate
        _, _, j, k = best
        mask = X[ids, j] <= k
        return [j, k, build(ids[mask], depth + 1), build(ids[~mask], depth + 1)]

    return build(np.arange(len(y)), 0)


def estimate(h, x):
    while type(h) == list:
        h = h[2] if x[h[0]] <= h[1] else h[3]
    return h


def vote41(snapshot, features):
    return [sum(estimate(tree, x) for tree in snapshot) for x in features]


def best41(scores):
    return max(range(len(scores)), key=scores.__getitem__)


def train(folder):
    tables = dict(full=[], mask=[], base=[])
    log = []
    for batch in range(4):
        cases = logs(folder, batch)
        X = []
        Y = []
        checks = Counter()
        for case in cases:
            for x, y in case["rows"]:
                rows = [inputs41(row) for row in x]
                X.extend(rows)
                Y.extend(y)
                for name, forest in tables.items():
                    p = best41(vote41(forest, rows))
                    checks[name] += int(y[p] > y[0]) - int(y[p] < y[0])
        for name, fields in (
            ("full", range(len(X[0]))),
            ("mask", range(10, 16)),
            ("base", range(16)),
        ):
            tables[name].append(induce(X, Y, fields))
        log.append(dict(round=batch + 1, n=len(Y), prior=checks))
        print(log[-1], flush=True)
    put(HOME41 / "weights.json", dict(**tables, log=log))


if __name__ == "__main__":
    train(Path(sys.argv[1]))
