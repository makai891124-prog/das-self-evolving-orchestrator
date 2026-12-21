"""Learn a finite decision tree from failed generated programs and active challenges."""

from .review import *
from fractions import Fraction


def features(u, v, signals):
    bits = [int(i in z) for z in (u, v) for i in range(7)]
    return bits + signals


def classify(tree, bits):
    while isinstance(tree, list):
        tree = tree[1 + bits[tree[0]]]
    return tree


def grow(rows):
    # Gini split, with deterministic ties. Even zero-gain splits are allowed.
    labels = {v for _, v in rows}
    if len(labels) == 1:
        return labels.pop()
    cuts = []
    for i in range(len(rows[0][0])):
        right = [v for x, v in rows if x[i]]
        left = [v for x, v in rows if not x[i]]
        if min(len(left), len(right)):
            cuts.append(
                (
                    sum(
                        Fraction(sum(a) * (len(a) - sum(a)), len(a))
                        for a in [left, right]
                    ),
                    i,
                )
            )
    _, i = min(cuts)
    return [i] + [grow([(x, v) for x, v in rows if x[i] == b]) for b in (0, 1)]


@lru_cache(65536)
def answer(s, a, b):
    v = run(parse_cached(s), list(a), list(b))
    if type(v) not in (int, bool) or int(v) not in (0, 1):
        raise ValueError("not a bit")
    return int(v)


@lru_cache(None)
def parse_cached(s):
    return parse(s, "stable")


def learn():
    learned = read(HERE / "inferred.json")
    relation = check_relation(learned["relation"])
    reviewed = read(HERE / "validated.json")
    src = read(HERE / "review.json")
    # Use viable model programs as new features. Collapse exact duplicates.
    signals = []
    for k, tests in reviewed["checked"].items():
        s = src[k]["text"]
        if s not in signals:
            signals.append(s)
    domain = cases(relation)
    training = []
    for a, b, label in domain:
        z = [answer(s, tuple(a), tuple(b)) for s in signals]
        training.append((features(a, b, z), label))
    selected = set(i for i, (a, b, _) in enumerate(domain) if len(a) == len(b) == 1)
    trace = []
    while True:
        tree = grow([training[i] for i in sorted(selected)])
        failures = [i for i, (x, y) in enumerate(training) if classify(tree, x) != y]
        examples = sorted(
            failures, key=lambda i: (len(domain[i][0]) + len(domain[i][1]), i)
        )[:16]
        trace.append(
            dict(
                training=len(selected),
                errors=len(failures),
                counterexamples=[domain[i] for i in examples],
            )
        )
        if not failures:
            break
        selected.update(examples)

    def used(t):
        return set() if type(t) == int else {t[0]} | used(t[1]) | used(t[2])

    return dict(
        tree=tree,
        signals=signals,
        active=sorted(used(tree)),
        trace=trace,
        domain=len(domain),
        sources=[v[0] for v in relation_matrix(relation)],
    )


def monitor(model):
    tree = model["tree"]
    active = set(model["active"])

    @lru_cache(None)
    def prediction(a, b):
        values = [
            answer(s, a, b) if i + 14 in active else 0
            for i, s in enumerate(model["signals"])
        ]
        return classify(tree, features(a, b, values))

    @lru_cache(None)
    def apply(mask):
        return tuple(
            all(prediction(a, b if source == "masked" else (0,)) for a, b in mask)
            for source in model["sources"]
        )

    return apply


if __name__ == "__main__":
    z = learn()
    print(z["active"], [(v["training"], v["errors"]) for v in z["trace"]])
    put(HERE / "monitor.json", z)
