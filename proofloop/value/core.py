"""No libraries, tools, task identity, full targets, or completions at decision time."""


def point(x, y, q):
    if len(x) < 2:
        return y[0]
    a, b = x[0], x[1]
    d, e = y[0], y[1]
    if a == b:
        return d
    m = (e - d) * (q - a) // (b - a) + d
    return m


def scale(v):
    a = min(v)
    span = max(1e-12, max(v) - a)
    return [round(1000 * (t - a) / span) for t in v]


def compress(x, y):
    order = sorted(range(len(x)), key=x.__getitem__)
    n = len(x) // 2
    groups = order[:n], order[-n:]
    return [[sum(v[i] for i in group) // n for group in groups] for v in (x, y)]


def original(x, y, q):
    if not x:
        return 0
    total = 0
    for i in range(len(x)):
        total += abs(y[i] - (y[0] + (y[-1] - y[0]) * i // len(x)))
    return total // len(x) + abs(y[0] + (y[-1] - y[0]) * q // len(x) - y[0])


def choose(mode, points, loss, queries, predictor=point):
    # Each raw coordinate supplies two robust endpoints to the generated predictor.
    # Tied coordinates are omitted. Constant forecasts cannot change a ranking.
    score = [0] * len(queries)
    for j, col in enumerate(zip(*points)):
        x, y = compress(col, loss)
        if x[0] == x[1]:
            continue
        test = [predictor(x, y, t) for t in col]
        error = sum(abs(t - v) for t, v in zip(test, loss))
        average = sum(loss) // len(loss)
        base = sum(abs(v - average) for v in loss)
        weight = {
            "equal": 1,
            "fit": max(0, base - error),
            "spread": abs(y[1] - y[0]),
            "vote": 1,
        }[mode]
        for i, q in enumerate(queries):
            pred = predictor(x, y, q[j])
            score[i] += weight * (
                int(pred < average) * -1
                if mode == "vote"
                else max(-1000, min(2000, pred))
            )
    return min(range(len(score)), key=score.__getitem__)
