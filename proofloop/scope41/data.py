"""Metered proposal comparison. Never take objective values from the candidate set at inference."""

from .replay import *


def choices41(tape, a, t, options):
    # Repeated points are masked in every adaptive method. Keep the fixed rule first on ties.
    m = tape.default
    order41 = list(dict.fromkeys([m] + list(range(7))))
    seen = set()
    ks = []
    for k in order41:
        if options[k] is not None and options[k] not in seen:
            seen.add(options[k])
            ks.append(k)
    return ks


def sense(a, opts, ks, t):
    x = np.asarray([z for _, z in a], dtype=float)
    losses = [float(y) for y, _ in a]
    ids = np.argsort(losses, kind="stable")
    b = x[ids[0]]
    n, d = x.shape
    edits = np.array([opts[k] for k in ks]) - b
    sq = (edits**2).sum(axis=1)
    shifted = x - b
    distances = np.maximum(1e-10, sq)
    # Project the observed displacements onto each candidate direction.
    alignment = (shifted @ edits.T) / distances
    quarter = max(n // 4, 1)

    def mean(z):
        return z.mean(axis=0)

    good = mean(alignment[ids[1 : quarter + 1]])
    bad = mean(alignment[ids[-quarter:]])
    late = mean(alignment[-6:])
    # A local linear fit with ridge proportional to average squared displacement.
    ranks = np.array(order(losses), dtype=float)
    ranks /= max(1, ranks.max())
    gram = shifted @ shifted.T
    cov = gram + np.eye(n) * max(1e-8, gram.trace() / n / 8)
    weights = np.linalg.solve(cov, ranks)
    forecast = edits @ (shifted.T @ weights)
    signs = np.sign(edits).sum(axis=1)
    norm = np.sqrt(distances)
    changed = np.count_nonzero(edits, axis=1)
    move = np.sign(edits.sum(axis=1))
    # Stable integer features including a candidate's proximity to past paid observations.
    proximity = np.sqrt(
        np.maximum(0, (np.diag(gram)[:, None] + sq - 2 * shifted @ edits.T).min(axis=0))
    )
    q = np.stack(
        [
            good,
            bad,
            late,
            forecast,
            norm / 10,
            signs,
            changed,
            proximity / 10,
            move,
            good - bad,
        ],
        axis=1,
    )
    rows = np.clip(np.rint(np.round(q * 100, 7)), -9999, 9999).astype(int).tolist()
    for k, row in zip(ks, rows):
        row.extend(
            [
                t,
                int(np.all(np.abs(b) == 5)),
                k,
                int(round(ranks[-1] * 100)),
                int((ranks == 0).sum()),
                int(d),
            ]
        )
    return rows


def lessons(tag):
    output = []
    for b, off in product([0, 1], [False, True]):
        block = []
        for idx, tape, obs in old_cases(tag, b, off):
            # Alternate between the old policy and the one-bit controller. Keep one reference path only.
            k = tape.default if (idx[-1] + int(off)) % 2 == 0 else obs["pick"]
            path = tape.paid(k)[0]
            tape.obj.reset()
            calls = 0
            rows = []
            for t in range(len(tape.vectors)):
                a = path[: len(tape.start) + t]
                known = {x for _, x in a}
                opts = [None if p in known else p for p in tape.menu(a, t)]
                ks = choices41(tape, a, t, opts)
                if len(ks) < 2:
                    continue
                features = sense(a, opts, ks, t)
                vals = [tape.obj.buy(list(opts[j]))[0] for j in ks]
                calls += len(ks)
                best = view(a)
                if k in ks:
                    assert vals[ks.index(k)] == path[len(a)][0]
                # Relative improvement now, not future best-of-seven supervision.
                ranks = order([min(best, y) for y in vals] + [best])
                grades = [
                    int(100 * (ranks[-1] - r) / max(1, ranks[-1])) for r in ranks[:-1]
                ]
                rows.append((features, grades))
            query_meter(tape.row, calls)
            block.append(dict(idx=idx, calls=calls, rows=rows))
        output.append(block)
        print(tag, b, off, sum(v["calls"] for v in block), flush=True)
    return output


def collect41(folder):
    folder.mkdir(parents=True, exist_ok=True)
    with ProcessPoolExecutor(max_workers=5) as pool:
        parts = list(pool.map(lessons, AREAS))
    stamps = []
    for j, blocks in enumerate(zip(*parts, strict=True)):
        data = list(interleave(blocks))
        put(folder / f"lessons{j}.json", data)
        stamps.append(
            dict(
                digest=digest(data),
                cases=len(data),
                calls=sum(v["calls"] for v in data),
                states=sum(len(v["rows"]) for v in data),
            )
        )
    put(HOME41 / "meter.json", stamps)


if __name__ == "__main__":
    collect41(Path(sys.argv[1]))
