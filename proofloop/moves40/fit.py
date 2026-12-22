"""Fit the v40 online head only on v39 targets. The v37 prefix and feature extractor are frozen."""

from .synthesize import *
from concurrent.futures import ProcessPoolExecutor


@lru_cache(None)
def old_space():
    return read(ROOT / "space.json")


def extract(block):
    x = features(old_space(), block)
    b, u, v = state40(block, 0)
    d = len(b)
    # Geometry and rank features from the metered prefix. No domain names or target IDs.
    quantized = int(all(abs(z) == 5 for _, row in block for z in row))
    x["corners" + str(quantized)] = 4
    x["logd" + str(d.bit_length())] = 2
    x["repeat" + str((36 - len(block)) // 3)] = 1
    x["overlap" + str(4 * sum(a == c for a, c in zip(b, u)) // d)] = 1
    x["agreement" + str(4 * sum(a == c == e for a, c, e in zip(b, u, v)) // d)] = 1
    return x


def trainpart(tag):
    f = policies()[0]
    lex = vocab()
    blocks = []
    for batch, off in product([0, 1], [False, True]):
        rows = []
        for i, task, seed in inputs39(tag, batch, off, batch == 1 and tag != "bbob"):
            p = play(f, task(0, 0), None, 0, False)[0]
            for j in (0, 1):
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                start = base(f, p, trip, fixed())[1]
                x = extract(start)
                s = seed + 800 + j
                y = [view(rollout(trip[0], start, c, s)[0]) for c in lex]
                baseline = view(extend(trip[0], start, "near", s)[0])
                rows.append(
                    dict(x=x, targets=credit(y), delta=[diff(v, baseline) for v in y])
                )
        blocks.append(rows)
        print(tag, batch, off, len(rows), flush=True)
    return blocks


def fit():
    n = len(vocab())
    model = Duel(n)
    blind = Duel(n)
    with ProcessPoolExecutor(max_workers=5) as pool:
        parts = list(pool.map(trainpart, DOMAINS))
    stages = []
    for batch in zip(*parts, strict=True):
        log = Counter()
        entries = list(interleave(batch))
        for d in entries:
            x = d["x"]
            p = rank_vote(model.export(), x, n)
            q = rank_vote(blind.export(), {"bias": 1}, n)
            log.update(n=1, vs_local=d["delta"][p], vs_blind=d["targets"][p][q])
            log["pick" + str(p)] += 1
            model.learn(x, d["targets"], 0)
            blind.learn({"bias": 1}, d["targets"], 0)
        stage = dict(
            weights=model.export(),
            blind=blind.export(),
            stats=log,
            receipt=digest(entries),
            updates=sum(h.updates for h in model.pairs.values()),
        )
        stages.append(json.loads(json.dumps(stage)))
        print(log, stage["updates"], flush=True)
    put(HOME40 / "router.json", stages)


if __name__ == "__main__":
    fit()
