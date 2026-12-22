"""Executable selection of revocation operators. Only the completed v43 panels are used."""

from .world import *


def breed(elites, epoch):
    rng = random.Random(449082 + epoch)
    tests = [
        tuple(rng.randint(-3, 4) for _ in range(k))
        for k in range(1, 11)
        for _ in range(6)
    ]
    parents = [r["index"] for r in read(HERE / "masks.json")["accepted"]]
    assert parents
    base = parents + ["none"] + [a for a, l in elites]
    pool = {}

    def add(a, l):
        sig = tuple(mask(a, t) for t in tests)
        if any(min(u) == 0 for u in sig):
            pool.setdefault((sig, l), (a, l))

    for a, l in elites:
        add(a, l)
    for a in parents:
        add(a, 1 + epoch % 3)
    add("none", 3)
    for _ in range(300):
        if len(pool) >= 14:
            break
        a = rng.choice(base)
        for j in range(rng.randint(1, 3)):
            op = rng.choice(
                [
                    "invert",
                    "delta",
                    "shift",
                    "not",
                    "flip",
                    "prefix",
                    "and",
                    "or",
                    "xor",
                ]
            )
            a = [op, a, rng.choice(base)] if op in ("and", "or", "xor") else [op, a]
        if len(str(a)) < 150:
            add(a, rng.randrange(4))
    return list(pool.values())


def trials(job):
    (tag, b), population, epoch = job
    result = []
    for idx, tape, path, n, d, f, r in old(tag, b, True):
        # Rotate the time of the intervention without looking at future losses.
        t = n + 1 + (idx[2] * 7 + idx[3] * 11 + b + epoch * 3) % (53 - n)
        signed = signs(path[:t], n)
        seen = {}
        calls = 0

        def assess(rule, m):
            key = (rule, m)
            if key not in seen:
                hist, _ = finish(tape, path[:t], n, f, rule, m)
                seen[key] = v.view(hist)
            return seen[key]

        packet = []
        for a, l in population:
            z = mask(a, signed)
            y = assess(l, z)
            x = assess(l, (1,) * len(signed))
            packet.append([v.diff(y, x), v.diff(y, v.view(path)), int(not all(z))])
        result.append([idx, t, len(seen) * (54 - t), packet])
    return result


def evolve():
    assert v.seal43() == read(v.HERE / "seal.json")
    assert archive.review43() == read(SRC / "review43.json")
    epochs = []
    elites = []
    for epoch in range(3):
        pop = breed(elites, epoch)
        samples = [
            r
            for block in parallel(trials, [(j, pop, epoch) for j in JOBS])
            for r in block
        ]
        scores = []
        for i, (expr, law) in enumerate(pop):
            a, b, h = zip(*(r[-1][i] for r in samples))
            scores.append(
                dict(
                    expr=expr,
                    law=law,
                    vs_visible=archive.count(a),
                    vs_old=archive.count(b),
                    hidden=sum(h),
                    witness=next((r[:2] for r in samples if r[-1][i][0] < 0), None),
                )
            )
        order = sorted(
            range(len(pop)),
            key=lambda i: (
                archive.net(scores[i]["vs_visible"]),
                archive.net(scores[i]["vs_old"]),
                -len(str(pop[i])),
            ),
            reverse=True,
        )
        elites = [pop[i] for i in order[:4]]
        epochs.append(
            dict(
                n=len(samples),
                calls=sum(r[2] for r in samples),
                scores=scores,
                order=order,
                digest=digest(samples),
            )
        )
        print("EVOLVE44", epoch, len(samples), scores[order[0]], flush=True)
    # Keep two learned operators and the strongest adverse operator for the external refutation.
    put(
        HERE / "inventions.json",
        dict(rounds=epochs, offer=elites[:2], attack=pop[order[-1]]),
    )


if __name__ == "__main__":
    evolve()
