"""Exact forks of the archived policies. All times are relative to the original tape."""

from ..reversal42.transfer import *
from ..conflict42 import obstruction
from .. import review42, retest42
import gzip

HERE = Path(__file__).parent
TRACES = LIVE.parent / "observe-v43"


def walk(ar, a, end, law):
    t = ar.t
    start = len(a)
    seen = {x for y, x in a}
    path = list(a)
    t.obj.reset()
    log = []
    for i in range(start - ar.size, end - ar.size):
        options = [None if z in seen else z for z in t.menu(path, i)]
        if i in (0, ar.half):
            ar.action(0, path, i, options)
        k = ar.action(law, path, i, options)
        x = options[k]
        log.append((k, x is None))
        if x is None:
            x = t.replace(path, i)
        y, z = t.obj.buy(list(x))
        assert tuple(z) == x and x not in seen and np.isfinite(y)
        path.append((y, x))
        seen.add(x)
    assert len(seen) == len(path) == end
    query_meter(t.row, end - start)
    return tuple(path), log


def initial(tape, bare, version):
    ar = Rich(tape) if version else Arena(tape)

    def act(f, prior):
        if version:
            return verdict(bank()[bare][-1], f, prior)
        head = previous.heads()["full"]
        return descend(head[1 + prior[0] if prior else 0], expanded(f))

    y, features, laws, moves, _ = ar.run(act, act, True)
    p, q = laws
    a, log = walk(ar, tape.start, ar.size + ar.half, p)
    assert moves[: len(log)] == [k for k, v in log]
    return ar, a, p, q, features[1][16], y, moves


def compare(ar, paid, p, q, old, log, keep=False):
    # Four alternative stopping-time decisions. A second fork uses the remaining absolute steps.
    pivot = len(paid) + (54 - len(paid)) // 2
    check = pivot + (54 - pivot) // 2
    mid = []
    grid = []
    fallback = []
    for i in range(4):
        b, first = walk(ar, paid, pivot, i)
        mid.append(b)
        for j in range(4):
            path, last = walk(ar, b, 54, j)
            grid.append(path)
            fallback.append(sum(v for k, v in first + last))
            if i == j == q:
                assert view(path) == old and log[ar.half :] == [
                    k for k, v in first + last
                ]
    own = grid[5 * q]
    before = view(own[:check])
    values = [view(g) for g in grid]
    diagonal = values[::5]
    counts = []
    for i, b in enumerate(mid):
        viable = set()
        paths = set()
        improved = set()
        qualifying = []
        clean = set()
        shared = []
        for j in range(4):
            path = grid[i * 4 + j]
            trajectory = tuple(x for v, x in path[pivot:])
            paths.add(trajectory)
            best = min(path, key=lambda it: it[0])
            last = best[1]
            ahead = diff(view(path[:check]), before) >= 0
            progress = diff(best[0], view(b)) == 1
            if progress:
                improved.add(last)
            ok = progress and ahead and diff(best[0], old) == 1
            if ok:
                viable.add(last)
                if not fallback[i * 4 + j]:
                    clean.add(last)
            qualifying.append(int(ok))
            shared.append(diff(best[0], values[4 * q + j]))
        counts.append(
            dict(
                paths=len(paths),
                fresh=len(improved),
                options=len(viable),
                clean=len(clean),
                viable=qualifying,
                versus=shared,
                immediate=diff(view(b), view(mid[q])),
            )
        )
    packet = dict(
        p=p,
        q=q,
        n=len(paid),
        pivot=pivot,
        queries=4 * (pivot - len(paid)) + 16 * (54 - pivot),
        fallback=fallback,
        score=[sum(diff(z, x) for x in values) for z in values],
        diagonal=[diff(z, diagonal[p]) for z in diagonal],
        counts=counts,
    )
    if keep:
        return packet, mid, grid
    return packet


def raw(a):
    # Rounding is part of the observation interface, never of the objective comparisons.
    return [[float(f"{float(y):.8g}"), list(x)] for y, x in a]


def old_cases43(tag, b, v, folder):
    picker = tasks.fresh if v else previous.fresh42
    root = REV if v else HOME
    archive = read(root / f"{tag}{b}.json")
    f = policies()[0]
    output = []
    for off in (0, 1):
        for flip in range(2 if v and tag != "bbob" else 1):
            key = f"{b}_{off}_{flip}"
            for i, task, s in picker(tag, b, bool(off), bool(flip)):
                if v and off != (b + i) % 2:
                    continue
                prior = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    saved = archive[key][4 * i + j]
                    for bare in range(1 + v):
                        a = base(f, prior, trip, BASELINE if bare else fixed())[1]
                        ar, hist, p, q, u, y, log = initial(
                            Tape(trip[0], a, s + 800 + j), bare, v
                        )
                        origin = saved[("main", "bare")[bare]] if v else saved
                        assert (
                            [p, q] == origin["laws"]
                            and u == origin["mid"]
                            and log == origin["moves"]
                        )
                        assert len(a) == origin["prefix"]
                        r = compare(ar, hist, p, q, y, log)
                        assert r["diagonal"] == origin["options" if v else "final"]
                        if not v:
                            assert (
                                diff(-r["score"][q * 5], -r["score"][(4 - q) * 5])
                                == origin["delta"]["inverted"]
                            )
                        output.append(
                            dict(
                                idx=[v, tag, b, i, j, off, flip, bare],
                                raw=raw(hist),
                                progress=u,
                                **r,
                            )
                        )
    with gzip.open(
        folder / f"{v}_{tag}_{b}.gz", "wt", encoding="utf8", compresslevel=2
    ) as fp:
        json.dump(output, fp, separators=(",", ":"))
    n = sum(x["queries"] for x in output)
    print(v, tag, b, len(output), n, flush=True)
    return dict(job=[tag, b, v], rows=len(output), fork_calls=n, sha=digest(output))


def cases(folder):
    for part in read(HERE / "meter.json")["parts"]:
        tag, b, v = part["job"]
        with gzip.open(folder / f"{v}_{tag}_{b}.gz", "rt", encoding="utf8") as fp:
            rows = json.load(fp)
        assert digest(rows) == part["sha"]
        yield from rows


def build(folder):
    assert seal() == read(REV / "seal.json")
    assert review42.audit() == read(SRC / "review42.json")
    assert retest42.audit_again() == read(SRC / "retest42.json")
    assert obstruction(False, 0) == read(SRC / "conflict42.json")["first"][0]
    folder.mkdir(parents=True, exist_ok=True)
    args = [
        (tag, b, v, folder) for v in (0, 1) for tag in previous.SIZES42 for b in (0, 1)
    ]
    with ProcessPoolExecutor(max_workers=min(9, os.cpu_count() or 2)) as pool:
        futures = [pool.submit(old_cases43, *job) for job in args]
        parts = [f.result() for f in futures]
    n = sum(x["rows"] for x in parts)
    assert n == 4464
    put(
        HERE / "meter.json",
        dict(n=n, calls=sum(x["fork_calls"] for x in parts), parts=parts),
    )


if __name__ == "__main__":
    build(Path(sys.argv[1]))
