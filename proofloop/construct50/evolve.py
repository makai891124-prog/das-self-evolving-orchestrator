"""Walk forward on old native objectives. Mutations see only earlier batches."""

from .world import *
import gzip
from concurrent.futures import ProcessPoolExecutor
import os


def propose_genes(parents, stage):
    n = 7 + len(programs())
    genes = list(parents)
    for i in range(n):
        if i == 4:
            continue  # per-trajectory constant
        for sign in [1, -1]:
            g = [1] + [0] * n
            g[i + 1] = sign
            genes.append(g)
    rng = random.Random(50500 + stage)
    while len(genes) < 36:
        g = rng.choice(parents or genes).copy()
        h = rng.choice(genes)
        j = rng.randrange(1, n + 1)
        g[j] = rng.choice([-2, -1, 1, 2])
        if rng.randrange(2):
            g = [1] + [max(-4, min(4, u + v)) for u, v in zip(g[1:], h[1:])]
        g[0] = rng.choice([1, 1, 1, 2, 3, 4])
        if g not in genes:
            genes.append(g)
    return genes


def count(d):
    return [int((d > 0).sum()), int((d == 0).sum()), int((d < 0).sum())]


def score(rows, genes):
    y = np.asarray([[z[1] for z in r["rows"]] for r in rows])
    old = y[:, :, 0]
    gain = np.sign(old - y[:, :, 3])
    change = np.sign(y[:, :, 2] - y[:, :, 3])
    novel = y[:, :, 3] < np.array([z["floor"] for z in rows])[:, None]
    family = np.array([r["id"][1] for r in rows])
    net = np.array([gain[family == t].sum(0) for t in sorted(set(family))])
    # Omit each pair of the most favorable families. Tie break by evidence value.
    robust = net.sum(0) - np.maximum(np.sort(net, axis=0)[-2:], 0).sum(0)
    result = []
    for j, g in enumerate(genes):
        result.append(
            dict(
                gene=g,
                robust=int(robust[j]),
                net=int(gain[:, j].sum()),
                extra=int(novel[:, j].sum()),
                record=count(gain[:, j]),
                late=count(change[:, j]),
                classes=int(np.sign(net[:, j]).sum()),
                model=any(g[8:]),
            )
        )
    order = sorted(
        range(len(genes)),
        key=lambda j: (
            result[j]["robust"],
            result[j]["classes"],
            result[j]["extra"],
            result[j]["net"],
            sum(change[:, j]),
            -sum(map(abs, genes[j])),
        ),
        reverse=True,
    )
    distinct = []
    for j in order:
        if all(
            any(
                z["alias"][8 + len(genes) + j] != z["alias"][8 + len(genes) + k]
                for z in rows
            )
            for k in distinct
        ):
            distinct.append(j)
    return result, distinct


def train(root):
    root.mkdir(parents=True, exist_ok=True)
    index = []
    parents = []
    with ProcessPoolExecutor(max_workers=min(8, os.cpu_count() or 2)) as pool:
        for stage in range(4):
            genes = propose_genes(parents, stage)
            groups = list(
                pool.map(batch, [(t, stage, genes) for t in PANEL[stage // 2].SIZES])
            )
            rows = sum(groups, [])
            results, order = score(rows, genes)
            parents = [genes[i] for i in order[:5]]
            log = dict(
                stage=stage,
                n=len(rows),
                digest=digest(rows),
                calls=sum(r["calls"] for r in rows),
                scores=results,
                order=order,
                champion=parents[0],
                prior=results[0] if stage else None,
            )
            index.append(log)
            with gzip.open(root / f"wave{stage}.gz", "wt") as f:
                json.dump(rows, f, separators=(",", ":"))
            print(
                "EVOLVE50",
                stage,
                len(rows),
                results[order[0]],
                "next parents",
                parents,
                flush=True,
            )
    put(HERE / "index.json", index)


if __name__ == "__main__":
    train(Path(sys.argv[1]))
