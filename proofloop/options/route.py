"""Online selection among default, archived and generated operations, before or after one observation."""

from .repair import *
from math import isqrt


def shortlist():
    score = read(ROOT37 / "checks.json")["paired"]
    return ["base", "legacy"] + [
        max(
            (k for k, v in score if k.startswith(prefix)),
            key=lambda k: sum(dict(score)[k]),
        )
        for prefix in ["closed", "open", "pivot"]
        if any(k.startswith(prefix) for k, v in score)
    ]


@lru_cache(None)
def operation(k):
    if k == "base":
        return None
    if k == "legacy":
        return "legacy"
    return decode(
        read(ROOT37 / ("repairs.json" if k.startswith("pivot") else "ideas.json"))[k][
            "text"
        ],
        "move",
    )


def coordinates(r, p):
    X, Y, u, s = v34.prefix(r, p)
    ranks = order(Y)
    d = len(u)
    # Variable radii inside a common ball. Inputs are paid, label free, and have no task identifiers.
    values = list(map(lambda x: x - 6, ranks))
    total = sum(map(len, X))
    values.extend(
        [
            sum(abs(z) == 1000 for q in X for z in q) * 16 // total,
            len(set(Y)),
            min(d.bit_length(), 10),
            sum(y > 0 for y in Y),
            len(set(u)) * 12 // d,
            sum(z < 0 for z in u) * 12 // d,
        ]
    )
    if sum(v * v for v in values) >= 48**2:
        raise ValueError("outside chart")
    return values


def preparation(f, r, p, names):
    a, x = context(r, p)
    here = x["joint"]
    vec = coordinates(r, p)
    # Training and shadow replay run every arm. No arm can see another's terminal loss.
    pairs = []
    for k in names:
        early, signal0 = run(f, r, p, a, operation(k), False)
        if k == "base":
            baseinfo = signal0
            late = early
        else:
            late, seen = run(f, r, p, a, operation(k), True)
            if seen != baseinfo:
                raise ValueError("probe changed")
        pairs.append((early, late))
    return a, here, vec, baseinfo, list(zip(*pairs))


def credit(losses):
    return [[diff(a, b) for b in losses] for a in losses]


def storage(tag, cache):
    choices = shortlist()
    f = policies()[0]
    log = {}
    for batch, off in product([12, 13], [False, True]):
        name = str(batch) + ("_random" if off else "_halton")
        data = []
        for family, u, h, series, _ in source(tag, batch, off, cache):
            p = play(f, h, None, 0, False)[0]
            for g in series:
                r = g[1]
                a, x, vec, probe, (early, late) = preparation(f, r, p, choices)
                if early[0] != apply(f, r, p, a, "stay") or early[1] != apply(
                    f, r, p, a, "change4"
                ):
                    raise ValueError("v31/v35")
                signs = credit(early + late)
                data.append(dict(x=x, chart=vec, probe=probe, outcomes=signs))
        log[name] = data
        print(tag, name, len(data), flush=True)
    put(cache / ("features_" + tag + ".json"), log)


def weights(head, x):
    return sum(v * head.get(k, 0) for k, v in x.items())


def rank_vote(heads, x, n):
    points = [0] * n
    for i, j in combinations(range(n), 2):
        h = heads.get(str(i) + "_" + str(j), {})
        score = weights(h, x)
        if score > 0:
            points[i] += 1
        if score < 0:
            points[j] += 1
    return max(range(n), key=points.__getitem__)


class Duel:
    def __init__(self, n):
        self.n = n
        self.pairs = {(i, j): Online() for i, j in combinations(range(n), 2)}

    def export(self):
        return {str(i) + "_" + str(j): m.weights for (i, j), m in self.pairs.items()}

    def learn(self, x, table, offset):
        for (i, j), m in self.pairs.items():
            m.observe(x, table[i + offset][j + offset])


def enrich(x, z):
    return {**x, **{"response" + str(i) + "=" + str(v): 1 for i, v in enumerate(z)}}


def play_heads(model, x, z):
    n = len(model["names"])
    delay = weights(model["timing"], x) > 0
    now = rank_vote(model["now"], x, n)
    blind = rank_vote(model["blind"], x, n)
    after = rank_vote(model["after"], enrich(x, z), n)
    return dict(
        main=n + after if delay else now,
        hidden=n + blind if delay else now,
        always_now=now,
        always_wait=n + after,
        masked_wait=n + blind,
        without_new=rank_vote(model["old"], x, 2),
    )


def train(cache):
    names = shortlist()
    n = len(names)
    now, blind, after, old = Duel(n), Duel(n), Duel(n), Duel(2)
    timing = Online()
    archive = {tag: read(cache / ("features_" + tag + ".json")) for tag in TAGS}
    memory = []
    log = []
    policy = []

    def export():
        return dict(
            names=names,
            now=now.export(),
            after=after.export(),
            blind=blind.export(),
            old=old.export(),
            timing=timing.weights,
        )

    for key in archive["bits"]:
        c = Counter()
        for r in interleave([archive[t][key] for t in TAGS]):
            x, z, g = r["x"], r["probe"], r["outcomes"]
            decision = play_heads(export(), x, z)
            i, j = decision["always_now"], decision["always_wait"]
            timed = timing.observe(x, g[j][i])
            assert decision["main"] == (j if timed else i)
            c.update(
                examples=1,
                wait=int(timed),
                net=g[decision["main"]][0],
                extra_information=g[j][decision["masked_wait"]],
            )
            now.learn(x, g, 0)
            old.learn(x, g, 0)
            blind.learn(x, g, n)
            after.learn(enrich(x, z), g, n)
            memory.append([r["chart"], [sum(g[i][:n]) for i in range(n)]])
        print(key, c, flush=True)
        log.append(c)
        policy.append(json.loads(json.dumps(export())))
    put(ROOT37 / "weights.json", dict(rounds=log, snapshots=policy, landmarks=memory))


if __name__ == "__main__":
    if sys.argv[1] == "train":
        train(Path(sys.argv[2]))
    else:
        storage(sys.argv[1], Path(sys.argv[2]))
