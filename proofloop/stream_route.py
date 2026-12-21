"""Local online adaptation and a second, disjoint instance split. Never writes the frozen route."""

from .scope.blind import *
from .scope.train import interleave
import json

SRC = HERE.parent
KINDS = ("warm", "reset")
KEYS = ("joint", "risk")


class Front:
    def __init__(self, state=None):
        self.heads = {k: restore_online(state[k]) if state else Online() for k in KEYS}

    def snapshot(self):
        return {k: v.save() for k, v in self.heads.items()}

    def predict(self, k, x):
        return dot(self.heads[k].weights, x)

    def feedback(self, k, x, label):
        if k not in KEYS or label not in (-1, 0, 1):
            raise ValueError("bad update")
        self.heads[k].observe(x, label)


def source(tag, batch, off, cache):
    # New seeds. Reuse the dimensions and task pools of the preceding study.
    if batch < 12:
        yield from fresh36(tag, batch, off, cache)
        return
    ctor = v34.rt.Bits

    def resized(k, n, i):
        return ctor(k, {81: 36, 121: 64}[n], i)

    with override.multiple(
        v34, CITIES=CITIES36[batch - 12], GRAPHS=GRAPHS36[batch - 12]
    ), override.object(v34.rt, "Bits", resized):
        yield from v34.fresh(tag, batch, off, cache)


def prepare(tag, cache):
    old = read(HERE / (tag + ".json"))
    f = policies()[0]
    dataset = {}
    for batch, off in product([10, 11], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        view = old[key]
        log = iter(view["records"])
        risk = {tuple(v["loc"]): v for v in view["scope"]["log"]}
        solver = []
        retests = []
        for family, u, h, series, _ in source(tag, batch, off, cache):
            p = play(f, h, None, 0, False)[0]
            raw = play(f, h, None, 0, True)[0]
            for c, g in enumerate(series):
                for t, r in enumerate(g):
                    a, x = context(r, p)
                    v = next(log)
                    if [family, u, c, t] != [v[k] for k in ("family", "u", "c", "t")]:
                        raise ValueError("drift")
                    solver.append([x["joint"], v["effect"]])
            for j, k, r, a, b, _ in boundaries(f, raw, series[0], series[1][1]):
                loc = (family, u, j, k)
                if loc not in risk:
                    continue
                v = risk.pop(loc)
                inputs = (f, r, *next(cases(a, b)))
                n = v["n"]
                y = experiment(inputs, None, [0] * n)
                if y[0][-1] != y[1][-1]:
                    raise ValueError("not a tie")
                x = conditions(inputs, y)
                truth = any(
                    m >> (len(rec["words"][n - 1]) - 1)
                    for m, rec in zip(v["results"], menu().values(), strict=True)
                )
                retests.append([x, 1 if truth else -1])
        if risk or next(log, None):
            raise ValueError("missing record")
        dataset[key] = dict(joint=solver, risk=retests)
    put(cache / ("features_" + tag + ".json"), dataset)


def adapt(cache):
    data = {tag: read(cache / ("features_" + tag + ".json")) for tag in TAGS}
    original = read(HERE / "router.json")
    runs = {k: Front(original if k == "warm" else None) for k in KINDS}
    trace = []
    for off in ("halton", "random"):
        # Forward pass first, update only from paired receipts. Reload after each block.
        metrics = Counter()
        for k in KEYS:
            pool = [data[t]["10_" + off][k] for t in TAGS]
            for x, y in interleave(pool):
                for name, model in runs.items():
                    before = model.predict(k, x)
                    metrics[name + "_" + k] += y * (before > 0)
                    model.feedback(k, x, y)
        runs = {k: Front(json.loads(json.dumps(v.snapshot()))) for k, v in runs.items()}
        trace.append(metrics)
    candidates = {k: v.snapshot() for k, v in runs.items()}
    for key, r in candidates.items():
        calibration = [
            pair
            for tag in TAGS
            for off in ("halton", "random")
            for pair in data[tag]["11_" + off]["risk"]
        ]
        r["threshold"] = min(
            dot(r["risk"]["weights"], x) for x, y in calibration if y > 0
        )
        r["skips"] = sum(
            dot(r["risk"]["weights"], x) < r["threshold"] for x, y in calibration
        )
    put(SRC / "stream_weights.json", dict(candidates=candidates, updates=trace))
    print([(k, v["threshold"], v["skips"]) for k, v in candidates.items()])


def pin():
    if seal36() != read(HERE / "freeze.json"):
        raise ValueError("old seal")
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in [Path(__file__), SRC / "stream_weights.json", HERE / "freeze.json"]
    }


def confirm(tag, cache):
    if pin() != read(SRC / "stream_pin.json"):
        raise ValueError("new seal")
    original = read(HERE / "router.json")
    candidates = dict(
        initial=original, **read(SRC / "stream_weights.json")["candidates"]
    )
    f = policies()[0]
    summary = {}
    for batch, off in product([12, 13], [False, True]):
        logs = {k: Counter() for k in candidates}
        key = str(batch) + ("_random" if off else "_halton")
        for family, u, h, series, _ in source(tag, batch, off, cache):
            p = play(f, h, None, 0, False)[0]
            for g in series:
                for r in g:
                    a, x = context(r, p)
                    choices = {k: route(w, x) for k, w in candidates.items()}
                    effect = diff(
                        apply(f, r, p, a, "change4"), apply(f, r, p, a, "stay")
                    )
                    for k, m in logs.items():
                        val = choices[k] * effect
                        delta = val - choices["initial"] * effect
                        m.update(
                            n=1,
                            edit=int(choices[k]),
                            win=int(val > 0),
                            loss=int(val < 0),
                            up=int(delta > 0),
                            down=int(delta < 0),
                        )
        _, rows = cohort(tag, batch, off, cache, source, False)
        for r in rows:
            cost, target = bill(r, original["order"]["whole"])
            for k, v in candidates.items():
                pay = alarm(v, r) >= v["threshold"]
                logs[k].update(
                    pairs=1,
                    skip=int(not pay),
                    saved=cost * int(not pay),
                    full=cost,
                    miss=int(not pay and target),
                )
        summary[key] = logs
        print(
            tag,
            key,
            [(v["up"], v["down"], v["miss"]) for v in logs.values()],
            flush=True,
        )
    put(SRC / ("stream_" + tag + ".json"), summary)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "train":
        adapt(Path(sys.argv[2]))
        put(SRC / "stream_pin.json", pin())
    elif mode == "prepare":
        prepare(sys.argv[2], Path(sys.argv[3]))
    else:
        confirm(mode, Path(sys.argv[2]))
