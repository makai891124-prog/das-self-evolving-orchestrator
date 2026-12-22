"""Secondary sensitivity study only. Do not select an order using blind results."""

from .resolve42.blind import *
from contextlib import redirect_stdout
import io


def replicate(folder):
    data = grid(folder)
    outputs = []
    for j in range(10):
        # Same targets and entire groups. Vary the order in which each group can be learned.
        remap = []
        for b in range(2):
            maps = {}
            for tag, n in SIZES41.items():
                maps[tag] = sorted(range(n), key=lambda i: digest([j, b, tag, i]))
            remap.append(maps)
        blocks = [[], []]
        for r in data:
            tag, b, off, i, u = r["idx"]
            blocks[b].append(dict(r, idx=[tag, b, off, remap[b][tag][i], u]))
        with redirect_stdout(io.StringIO()):
            source, memory, attempts = optimize(blocks[0], "full", True)
            full, _, a = optimize(blocks[1], "full", True, source[-1], memory)
            bare, _, c = optimize(blocks[1], "transfer", True, source[-1])
        assert a[0]["before"] == c[0]["before"] == digest(source[-1])
        info = dict(
            id=j,
            order=remap,
            source=source[-1],
            memory=digest(memory),
            full=full[-1],
            transfer=bare[-1],
            attempts=digest([attempts, a, c]),
            choices=[[q["edit"] for q in x] for x in (a, c)],
        )
        outputs.append(info)
        print(j, info["choices"], len(memory), flush=True)
    put(SRC / "orders42.json", outputs)


def replay(tag, b):
    f = policies()[0]
    heads42 = heads()
    cross = read(SRC / "orders42.json")
    data = read(HOME / f"{tag}{b}.json")
    output = {}
    for off in range(2):
        key = f"{b}_{off}_0"
        rows = []
        for i, task, s in fresh42(tag, b, bool(off), False):
            p = play(f, task(0, 0), None, 0, False)[0]
            for j in range(4):
                recorded = data[key][4 * i + j]
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                a = base(f, p, trip, fixed())[1]
                ar = Arena(Tape(trip[0], a, s + 800 + j))
                scores = {}

                def run(h):
                    first = descend(h[0], expanded(init))
                    if first not in mids:
                        y, tr, _, _, _ = ar.run(first, first)
                        scores[first, first] = y
                        mids[first] = tr[1]
                    second = descend(h[first + 1], expanded(mids[first]))
                    pair = first, second
                    if pair not in scores:
                        scores[pair] = ar.run(*pair)[0]
                    return scores[pair]

                rank, tr, _, _, _ = ar.run(0, 0)
                init = tr[0]
                mids = {0: tr[1]}
                scores[0, 0] = rank
                one = run(heads42["single"])
                stages = [run(heads42[f"stage{t}"]) for t in range(1, 5)]
                y = stages[-1]
                assert diff(y, one) == recorded["delta"]["single"]
                assert [diff(z, rank) for z in stages] == [
                    recorded["relative"][f"stage{t}"] for t in range(1, 5)
                ]
                assert all(
                    diff(y, run(heads42[t])) == recorded["delta"][t]
                    for t in ["transfer", "issue", "no_model", "cold"]
                )
                reps = []
                for pair in cross:
                    A = run(pair["full"])
                    B = run(pair["transfer"])
                    reps.append(
                        [
                            diff(A, B),
                            diff(A, rank),
                            diff(A, one),
                            diff(B, rank),
                            diff(B, one),
                        ]
                    )
                rows.append(
                    dict(
                        i=i,
                        j=j,
                        stages=[diff(z, one) for z in stages],
                        reps=reps,
                        calls=ar.meter,
                    )
                )
        output[key] = rows
        print("ORDER42", tag, key, digest(rows), flush=True)
    return output


def run_all():
    assert seal() == read(HOME / "seal.json")
    jobs = [(t, b) for t in SIZES42 for b in [0, 1]]
    with ProcessPoolExecutor(max_workers=min(os.cpu_count() or 2, 8)) as pool:
        fs = [pool.submit(replay, *spec) for spec in jobs]
        results = {t + str(b): f.result() for (t, b), f in zip(jobs, fs, strict=True)}
    put(SRC / "replicates42.json", results)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        replicate(Path(sys.argv[1]))
    else:
        run_all()
