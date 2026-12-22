"""Learn the time of commitment from the measured return of continuing to observe.
No testing panel is used here. The previous deployed policy supplies the continuation value.
"""

from .stream import *

DYNAMIC = (
    41  # two clocks, five old decisions and 34 midpoint columns precede live trial data
)


def ballot(model, x, attack=-1):
    return v.select43(model, x, attack)


def payoff(r, j):
    # j=0 waits, j=1 locks in the original policy. Other labels consume the full remaining budget.
    return 0 if j < 2 else v.cmp(r["u"][j - 1], r["u"][0])


def resolve(rows, model, attack=-1):
    for t, r in enumerate(rows):
        a = ballot(model, r["x"], attack)
        if a:
            return t, a, payoff(r, a)
    return len(rows), 0, 0


def arrival(episode, old):
    items = []
    later = 0
    for r in reversed(episode["rows"]):
        x = r["x"]
        result = [later, 0] + [payoff(r, j) for j in range(2, 8)]
        items.append([x, result])
        action = ballot(old, x)
        later = result[action]
    return items


def split(r):
    tag, k, i, j, bare = r["idx"]
    return (i + int(k[0]) * 3 + list(archive.SIZES).index(tag)) % 5


def fit(memory, kind):
    x = np.array([x for x, y in memory], dtype=np.int64)
    y = np.array([y for x, y in memory], dtype=np.int64)
    assert x.shape[1] == DYNAMIC + 19
    cols = list(range(x.shape[1]))
    if kind == "plain":
        y = y[:, :6]
    if kind == "clock":
        cols = cols[:DYNAMIC]
    if kind == "now":
        y = y[:, 1:]
    return v.fit43(x, y, cols)


def run_history(data):
    memory = {z: [] for z in ["full", "plain", "clock"]}
    models = {z: [1] for z in memory}
    trace = []
    adversaries = Counter()
    for k in range(5):
        batch = [r for r in data if split(r) == k]
        perf = {}
        breakdown = {}
        for key in memory:
            actions = [resolve(r["rows"], models[key]) for r in batch]
            perf[key] = archive.count(z for t, a, z in actions)
            breakdown[key] = [sum(a == j for t, a, z in actions) for j in range(8)]
            for r in batch:
                memory[key].extend(arrival(r, models[key]))
        confirmed = []
        # Attempt to falsify every active live split on a new group before updating its weights.
        active = sorted(
            {h for tree in models["full"] for h in v.leaves(tree) if h >= DYNAMIC}
        )
        observed = [resolve(r["rows"], models["full"]) for r in batch]
        for j in active:
            alt = [resolve(r["rows"], models["full"], j) for r in batch]
            shifts = [v.cmp(a[2], b[2]) for a, b in zip(alt, observed)]
            impact = archive.count(shifts)
            adversaries[j] += archive.net(impact)
            confirmed.append(
                dict(
                    column=j,
                    changed=sum(a[:2] != b[:2] for a, b in zip(observed, alt)),
                    repair=impact,
                    witness=next(
                        (
                            [r["idx"], list(a), list(b)]
                            for r, a, b in zip(batch, observed, alt)
                            if a[2] < b[2]
                        ),
                        None,
                    ),
                )
            )
        for key in models:
            models[key] = fit(memory[key], key)
        trace.append(
            dict(
                stage=k,
                episodes=len(batch),
                points=len(memory["full"]),
                before=perf,
                decisions=breakdown,
                mutations=confirmed,
                model=models.copy(),
            )
        )
        print(
            "UPDATE44",
            k,
            len(batch),
            len(memory["full"]),
            perf,
            breakdown["full"],
            flush=True,
        )
    current = sorted(
        {j for tree in models["full"] for j in v.leaves(tree) if j >= DYNAMIC}
    )
    attack = max(current, key=lambda i: adversaries[i]) if current else -1
    # Choose a timing and action distribution once, on completed development traces.
    draws = [
        list(resolve(r["rows"], models["full"])[:2]) + [len(r["rows"])] for r in data
    ]
    immediate = fit([v for r in data for v in arrival(r, [1])[-1:]], "now")
    return dict(
        stages=trace,
        attack=attack,
        gain=adversaries[attack],
        prior=draws,
        immediate=immediate,
        options=options(),
    )


def store_cases(folder):
    data = load_cases(folder)
    # Text only, signed ordinal payoffs and features. No raw answers or generated model executable.
    p = HERE / "training.json"
    if p.is_file():
        assert read(p) == data
    else:
        p.write_bytes(
            (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )


def train():
    rows = read(HERE / "training.json")
    meter = read(HERE / "meter.json")
    pos = 0
    for p in meter["parts"]:
        block = rows[pos : pos + p["n"]]
        assert digest(block) == p["sha"] and sum(r["cost"] for r in block) == p["cost"]
        pos += len(block)
    assert pos == len(rows) == meter["n"]
    put(HERE / "weights.json", run_history(rows))


if __name__ == "__main__":
    if len(sys.argv) > 1:
        store_cases(Path(sys.argv[1]))
    train()
