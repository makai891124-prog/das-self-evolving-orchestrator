"""Reuse v37 weights as a frozen core and fit a new pairwise head on actual target queries."""

from .search import *


def collect():
    dev = list(development())
    moves = {}
    sensors = {}
    seen = set()
    failures = []
    for p, l in [("programs", "cycles"), ("pivot", "revision")]:
        logs = read(ROOT / (l + ".json"))
        for k, v in read(ROOT / (p + ".json")).items():
            try:
                if k.startswith(("move", "edit")) and "error" not in logs[k]:
                    moves.setdefault(ast.unparse(decode(v["text"], "move")), logs[k])
                if k.startswith(("observe", "measure")):
                    fn = decode(v["text"], "observe")
                    if (
                        len(fn.body) != 1
                        or not isinstance(fn.body[0], ast.Return)
                        or not isinstance(fn.body[0].value, ast.List)
                    ):
                        continue
                    for item in fn.body[0].value.elts:
                        src = "def observe(Y): return [" + ast.unparse(item) + "]"
                        try:
                            sig = tuple(
                                feature(decode(src, "observe"), block[1])[0]
                                for _, block, s in dev
                            )
                        except Exception:
                            continue
                        if len(set(sig)) > 1 and sig not in seen:
                            sensors[src] = len(set(sig))
                            seen.add(sig)
            except Exception:
                failures.append(k)
    novel = read(ROOT / "offspring.json")["results"]
    scored = {**moves, **novel}
    ranked = sorted(scored, key=lambda s: fitness(scored[s]), reverse=True)
    variants = []
    for src in ranked:
        if all(scored[src] != scored[other] for other in variants):
            variants.append(src)
        if len(variants) == 2:
            break
    assert variants and sensors
    tests = read(ROOT / "cycles.json")
    cmp = max(
        (k for k, d in tests.items() if k.startswith("disprove") and "error" not in d),
        key=lambda k: tests[k]["best_change"],
    )
    x = dict(
        moves=variants,
        sensors=list(sensors),
        counter=read(ROOT / "programs.json")[cmp]["text"],
        rejected=failures,
        scores=[scored[s] for s in variants],
    )
    print(x, flush=True)
    put(ROOT / "space.json", x)


def features(space, block):
    scores = order([y for y, x in block])
    out = {"bias": 1}
    for i, s in enumerate(space["sensors"]):
        z = interpret(decode(s, "observe"), scores)[0]
        if type(z) != int:
            raise ValueError("signal")
        out[f"m{i}={z}"] = 1
        out[f"c{i}={z//4}"] = 1
    return out


def arms(space):
    return [(h, k) for k in range(len(space["moves"])) for h in (2, 3)]


def generator(space, k):
    return decode(space["moves"][k], "move")


def train_domain(tag, folder):
    f = policies()[0]
    space = read(ROOT / "space.json")
    logs = []
    for batch, off in product([0, 1], [False, True]):
        cases = []
        for i, u, task in list_inputs(tag, batch, off, batch == 1, None):
            p = play(f, task(0, 0), None, 0, False)[0]
            rows = [task(1, 11 + 5 * j) for j in range(3)]
            b = base(f, p, rows, fixed())
            x = features(space, b[1])
            seed = 392300 + batch * 11000 + 100 * i + u
            loss = [
                view(extend(rows[0], b[h - 1], generator(space, k), seed)[0])
                for h, k in arms(space)
            ]
            cases.append(
                dict(x=x, targets=credit(loss), vs=[diff(v, view(b[-1])) for v in loss])
            )
        logs.append(cases)
        print(tag, batch, off, len(cases), flush=True)
    folder.mkdir(exist_ok=True, parents=True)
    put(folder / ("train_" + tag + ".json"), logs)


def train(folder):
    space = read(ROOT / "space.json")
    n = len(arms(space))
    model = Duel(n)
    blind = Duel(n)
    source = [read(folder / ("train_" + t + ".json")) for t in TYPES]
    rounds = []
    for parts in zip(*source, strict=True):
        c = Counter()
        for d in interleave(parts):
            x = d["x"]
            now = rank_vote(model.export(), x, n)
            empty = rank_vote(blind.export(), {"bias": 1}, n)
            c.update(n=1, net=d["vs"][now], vs_mute=d["targets"][now][empty])
            c["choose" + str(now)] += 1
            model.learn(x, d["targets"], 0)
            blind.learn({"bias": 1}, d["targets"], 0)
        print(c)
        rounds.append(
            json.loads(
                json.dumps(
                    dict(
                        stats=c,
                        weights=model.export(),
                        blind=blind.export(),
                        updates=sum(m.updates for m in model.pairs.values()),
                    )
                )
            )
        )
    put(ROOT / "router.json", rounds)


if __name__ == "__main__":
    if sys.argv[1] == "collect":
        collect()
    elif sys.argv[1] == "train":
        train(Path(sys.argv[2]))
    else:
        train_domain(sys.argv[1], Path(sys.argv[2]))
