"""Out-of-sample continuation memo experiment. Raw and generated keys get identical stopping rights."""

from .reuse35 import *


def check35():
    if seal35() != read(ROOT / "freeze.json"):
        raise ValueError("seal35")
    files = [
        SRC / k
        for k in (
            "reuse35.py",
            "boundaries35.json",
            "reuse35.json",
            "speed35.py",
            "words35.py",
        )
    ]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in files
    }


def run_cached(w, names, project, suffix):
    # A pair has exactly one position and one objective.
    task = w["r"][3]
    task.reset()
    pos = w["pos"]
    book = {}
    ends = [{}, {}]
    calls = steps = 0
    answers = [[], []]
    for k in names:
        for side, s in enumerate((w["x"], w["y"])):
            q = w["qs"][side][k]
            label = tuple(x >= 0 for x in q) if project else tuple(q)
            if suffix and label in ends[side]:
                answers[side].append(ends[side][label])
                continue
            m = [s.point, s.ceiling]
            best = s.paid
            for t in range(pos + 1, 4):
                idx = (
                    label
                    if t == pos + 1
                    else tuple(x >= 0 for x in q) if project else tuple(q)
                )
                if idx not in book:
                    value, z = task.buy(q)
                    book[idx] = (value, None if z is q else z)
                    calls += 1
                else:
                    value, z = book[idx]
                    if z is None:
                        z = q
                best = max(best, -value)
                if t < 3:
                    steps += 1
                    m, q = advance(w["f"], t + 14, m, -value, z)
            if suffix:
                ends[side][label] = best
            answers[side].append(best)
        if answers[0][-1] != answers[1][-1]:
            break
    return answers, calls, steps


def check_group(data, names, columns, repeats):
    stats = defaultdict(Counter)
    clock = [Counter() for _ in range(repeats)]
    methods = dict(
        direct=(False, False),
        effect=(True, False),
        raw_suffix=(False, True),
        generated=("effect" in columns, True),
    )
    for i, (loc, w) in enumerate(data):
        if w["proj"] and len(set(w["proj"].values())) != 2:
            raise ValueError("not binary")
        expected = charges(w, names, "memo", True)[2]
        for j in range(repeats):
            keys = list(methods)
            h = (i + j) % len(keys)
            for k in keys[h:] + keys[:h]:
                project, suffix = methods[k]
                start = perf_counter_ns()
                ans, calls, steps = run_cached(
                    w, names, project and w["proj"] is not None, suffix
                )
                clock[j][k] += perf_counter_ns() - start
                if ans != expected:
                    raise ValueError((k, loc))
                if not j:
                    stats[k].update(n=1, calls=calls, steps=steps)
    return stats, clock


def test(tag, cache, times):
    if check35() != read(SRC / "speedseal35.json"):
        raise ValueError("changed")
    study = read(ROOT / "choice.json")
    learned = read(SRC / "reuse35.json")
    name = learned["best"]
    cols = features(decode(read(SRC / "boundaries35.json")[name]["text"], "reuse"))
    if set(cols) - {"side", "position"} != {"effect"} or "side" not in cols:
        raise ValueError("unsupported compilation")
    results = {}
    timing = {}
    for batch, off in product([6, 7], [False, True]):
        k = str(batch) + ("_random" if off else "_halton")
        source = stream(
            tag, cache, batch, off, study["by_domain"][tag]["selected"], new
        )
        stats, wall = check_group(
            source, study["menu"]["order"], cols, 4 if times else 1
        )
        results[k] = stats
        timing[k] = wall
        print(tag, k, stats["generated"], flush=True)
    put(ROOT / ("speed_" + tag + ".json"), results)
    if times:
        put(times / ("speed_" + tag + ".json"), timing)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(SRC / "speedseal35.json", check35())
    else:
        test(
            sys.argv[1],
            Path(sys.argv[2]),
            Path(sys.argv[3]) if len(sys.argv) > 3 else None,
        )
