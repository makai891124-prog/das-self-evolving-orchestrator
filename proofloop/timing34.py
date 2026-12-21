"""Local wall time of suffix evaluation. Keep timings outside deterministic evidence."""

from .rejoin.blind import *
from statistics import median


def measure(cache, out):
    if seal34() != read(HOME / "freeze.json"):
        raise ValueError("invalid freeze")
    study = read(HOME / "induced.json")
    f = policies()[0]
    fn = programs()[study["policy"]["selected"]]
    bits = study["frozen"]["selected"]
    result = {}
    samples = {}
    for tag in TAGS:
        jobs = []
        for batch, off in product([0, 1], [False, True]):
            for family, u, h, g, _ in fresh(tag, batch, off, cache):
                prior = play(f, h, None, 0, True)[0]
                for c, group in enumerate(g):
                    r = group[0]
                    ref = rollout(f, r, prior)
                    q = vector(fn, rankvec(ref["queries"][0]))
                    z = rollout(f, r, prior, (0, q))
                    records = pair(ref, z, "action")
                    if tag not in samples and records["first"] < 4:
                        flags = [
                            [x == y for x, y in zip(a, b)]
                            for a, b, left in records["events"]
                        ]
                        meeting = [all(e[:3]) for e in flags]
                        if meeting and not meeting[0] and any(meeting):
                            samples[tag] = dict(
                                batch=batch,
                                off=off,
                                problem=family,
                                u=u,
                                regime=c,
                                flags=flags,
                                sign=records["sign"],
                            )
                    jobs.append(
                        (r[3], ref, origin(f, ref, prior), q, z["states"][-1].paid)
                    )

        def once(mode):
            shortcut, memo = MODES[mode]
            total = 0
            stamp = perf_counter_ns()
            for task, a, m, q, expected in jobs:
                best, calls, left = verify(
                    f, task, a, m, q, bits if shortcut else 0, memo
                )
                if best != expected:
                    raise ValueError("different answer")
                total += calls
            return (perf_counter_ns() - stamp) / 1000 / len(jobs), total

        calls = {k: once(k)[1] for k in MODES}
        times = defaultdict(list)
        keys = list(MODES)
        for j in range(8):
            seq = keys[j % 4 :] + keys[: j % 4]
            for k in seq if j < 4 else seq[::-1]:
                us, n = once(k)
                if calls[k] != n:
                    raise ValueError("drift")
                times[k].append(round(us, 3))
        result[tag] = dict(
            jobs=len(jobs),
            calls=calls,
            us=times,
            median={k: median(v) for k, v in times.items()},
        )
        print(tag, len(jobs), calls, result[tag]["median"], flush=True)
    put(out, dict(timing=result, late=samples))


if __name__ == "__main__":
    measure(Path(sys.argv[1]), Path(sys.argv[2]))
