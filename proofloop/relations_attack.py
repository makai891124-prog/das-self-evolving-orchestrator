"""Post-hoc adversarial audit. No withheld vector or new stream participates in refitting."""

from .relations.learn import *


def search(cache):
    doc = read(ROOT / "order.json")
    anchors, points = history()
    bank = [routes(replay(cache, k)) for k in NEW]
    ids = list(product((False, True), range(6)))
    tree = doc["trees"][doc["chosen"]]
    excluded = set(points)
    for i in range(3):
        excluded.update(candidates(243001 + i, sorted(excluded), 192))
    excluded.update(map(tuple, doc["withheld"][0]))
    # A separation experiment: vary a single coordinate, keeping the learned verdict fixed.
    seeds = [tuple(v) for v, h in doc["training"] if not h and not risk(tree, tuple(v))]
    pool = {}
    for v in seeds:
        for i, vs in enumerate(LEVELS):
            for y in sorted({0, *vs}):
                z = change(v, [(i, y)])
                if z not in excluded and unknown(z) and risk(tree, z) == 0:
                    pool.setdefault(z, (v, i))
    data = {}
    for v in [*seeds, *sorted(pool)]:
        data[v] = tuple(challenge(v, b, cap, u) for b in bank for cap, u in ids)
    if any(min(data[v]) < 0 for v in seeds):
        raise ValueError("seed")
    bad = [z for z in sorted(pool) if min(data[z]) < 0]
    report = dict(
        origins=len(seeds),
        interventions=len(pool),
        falsified=len(bad),
        axes=Counter(FIELDS[pool[z][1]] for z in bad),
    )
    if bad:

        def discriminate(v, z):
            patches = [
                p
                for p in synth
                if p[0] == "response" and observe_one(v, p) != observe_one(z, p)
            ]
            return patches[:1]

        synth = [["response", side, ()] for side in range(2)]
        # Repair candidates can also come from the new one-coordinate contradictions.
        synth += [
            ["response", side, ((i, y),)]
            for side in range(2)
            for i, V in enumerate(LEVELS)
            for y in V
        ]
        examples = []
        for z in bad:
            v, i = pool[z]
            hit = next(j for j, x in enumerate(data[z]) if x < 0)
            examples.append(
                dict(
                    before=v,
                    after=z,
                    coordinate=FIELDS[i],
                    tag=list(NEW)[hit // 12],
                    budget_route=ids[hit % 12],
                    first=-data[z][hit],
                    detector=discriminate(v, z),
                )
            )
        report["separable"] = sum(bool(q["detector"]) for q in examples)
        report["examples"] = examples[:5]
        # Separate diagnostic from repair. Grow a new discriminator on the old
        # zero votes alone. No vote, including unanimous quiet, can settle.
        split = fit(data, [["raw", i] for i in range(12)] + synth)
        test = set()
        rng = Random(2411357)
        for _ in range(10000):
            v = rng.choice(seeds)
            z = change(
                v, [(i, rng.choice(LEVELS[i])) for i in rng.sample(range(12), 2)]
            )
            if (
                z not in excluded
                and z not in data
                and risk(tree, z) == 0
                and unknown(z)
            ):
                test.add(z)
        truth = {
            v: tuple(challenge(v, b, cap, u) for b in bank for cap, u in ids)
            for v in sorted(test)
        }
        report["repair"] = dict(
            split=split,
            new=len(test),
            broken=sum(min(z) < 0 for z in truth.values()),
            flagged=sum(risk(split, v) > 0 for v in test),
            missed=sum(risk(split, v) == 0 and min(truth[v]) < 0 for v in test),
        )
    put(ROOT / "challenges.json", report)
    print(str(report)[:600])


if __name__ == "__main__":
    search(Path(sys.argv[1]))
