"""After the main freeze, also stress recoding upstream of the inherited quantizer."""

from .frames.bench import *
from time import perf_counter_ns
from statistics import median


def play(f, r, old, offset, exact):
    task = r[3]
    paid, _ = start(task, r[4], r[5])

    def score(y):
        return -(y + offset) if exact else scalar(y + offset)

    a = 0
    if old is not None:
        z = [score(y) for y, p in paid] + [old[1]]
        a = act(strategies()["learned"], order(z) if exact else z)
    mem = []
    best = None
    path = []
    for i in range(18):
        y, p = paid[i]
        v = score(y)
        # The inherited writer only compares a new score and its previous record.
        # Give that writer the outcome of their exact comparison, preserving ties.
        x = rankvec(p)
        if exact:
            if best is None:
                temp = 0
            else:
                temp = int(v > best) - int(v < best)
                mem = [mem[0], 0]
        else:
            temp = v
        mem, q, _ = step(f, x, temp, i, mem)
        if best is None or v >= best:
            best = v
        if 13 <= i < 17:
            if a == 2 and i == 13:
                q = [u / 200 for u in old[0]]
            loss, z = task.buy(q)
            path.append(tuple(z))
            paid.append((loss, z))
    return [mem[0], best], a, task.finish(paid), path


def measure(tag, folder):
    if lock() != read(ROOT32 / "freeze.json"):
        raise ValueError("unsealed")
    f = policies()[0]
    stats = {}
    elapsed = {}
    for off in (False, True):
        counts = Counter()
        rows = []
        entries = read(ROOT32 / (tag + ".json"))[str(off)]["records"]
        for n, v, reg, h, group, extra in schedule(tag, folder, off):
            prior = {
                (ex, shift): play(f, h, None, shift, ex)[0]
                for ex, shift in product((False, True), (0, 100000))
            }
            for r in group:
                arms = {
                    (ex, shift): play(f, r, old, shift, ex)
                    for (ex, shift), old in prior.items()
                }
                base = arms[False, 0]
                ref = entries[len(rows)]
                if ref["moves"]["learned"] != base[1] or ref["delta"]["near"] != diff(
                    base[2], solve("near", r[3], r[5], off, r[4])[0]
                ):
                    raise ValueError("reproduction")
                rows.append((r, prior[False, 0], base[2]))
                counts["n"] += 1
                for label, a, b in [
                    ("quantized", base, arms[False, 100000]),
                    ("exact", arms[True, 0], arms[True, 100000]),
                    ("replace", base, arms[True, 0]),
                ]:
                    counts[label + "_action"] += int(a[1] != b[1])
                    counts[label + "_path"] += int(a[3] != b[3])
                    counts[label + "_win"] += int(diff(b[2], a[2]) > 0)
                    counts[label + "_loss"] += int(diff(b[2], a[2]) < 0)
        stats[str(off)] = dict(counts)
        print(tag, off, counts, flush=True)
        sample = rows[:: max(1, len(rows) // 32)]
        times = defaultdict(list)
        for j in range(4):
            labels = ["near", "learned"]
            for k in labels[:: 1 if j % 2 else -1]:
                starttime = perf_counter_ns()
                if k == "near":
                    trial = [solve(k, r[3], r[5], off, r[4])[0] for r, u, y in sample]
                else:
                    trial = [play(f, r, u, 0, False)[2] for r, u, y in sample]
                times[k].append((perf_counter_ns() - starttime) / 1000 / len(sample))
                if k == "learned" and trial != [y for r, u, y in sample]:
                    raise ValueError("timed drift")
        elapsed[str(off)] = {k: round(median(v), 2) for k, v in times.items()}
    put(ROOT32.parent / ("loss32_" + tag + ".json"), stats)
    if len(sys.argv) > 3:
        put(Path(sys.argv[3]), elapsed)


if __name__ == "__main__":
    measure(sys.argv[1], Path(sys.argv[2]))
