"""Post-freeze cost check. Bind only the learned path on the existing records."""

from .decision.learn import *


def compact(P, off):
    name = "isolated" if off else "policy"
    result = read(HOME / "switch.json")[name]
    doc = read(HOME / (name + ".json"))
    plan = doc["final"]["audited" if off else "best"]
    path = read(HOME / "policy.json")["schema"][result["winner"]]
    seq = experiment(off)
    get = getter(path)

    def collect():
        keys = [
            sum(
                int(get(x) != get(y)) << i
                for i, (x, y) in enumerate(zip(run_one(a, seq), run_one(b, seq)))
            )
            for a, b in P
        ]
        return [plan["rates"].get(str(table(plan)[k]), plan["fallback"]) for k in keys]

    def count():
        return [
            sum(x[2][0] != y[2][0] for x, y in zip(run_one(a, seq), run_one(b, seq)))
            for a, b in P
        ]

    def full():
        return probe(P, dict(plan, channel=result["winner"]), doc["docs"])

    tests = dict(compact=collect, full=full, count=count)
    records = defaultdict(list)
    truth_ = full()
    if collect() != truth_:
        raise ValueError("optimization changed prediction")
    order_ = list(tests)
    for i in range(6):
        for k in order_[i % 3 :] + order_[: i % 3]:
            e.decide.cache_clear()
            t = perf_counter_ns()
            x = tests[k]()
            records[k].append(perf_counter_ns() - t)
            if k != "count" and x != truth_:
                raise ValueError("different risk")
    print(off, {k: round(median(v) / 1e6, 2) for k, v in records.items()}, flush=True)
    return records


if __name__ == "__main__":
    P = sum(panels()[3:], [])
    data = [compact(P, off) for off in [False, True]]
    if len(sys.argv) > 1:
        put(Path(sys.argv[1]), data)
