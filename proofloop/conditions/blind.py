"""Freeze development before opening any new episodes. Report each domain separately."""

from .laws import *
import networkx as nx

DOMAINS = ("graphs", "tables", "bbob", "bits")
SOURCES = {
    "AER": dict(Affairs=601, CASchools=420, GrowthDJ=121, MASchools=220),
    "agridat": {
        "holshouser.splitstrip": 160,
        "ilri.sheep": 882,
        "kreusler.maize": 165,
        "minnesota.barley.weather": 719,
    },
    "Stat2Data": dict(Fertility=333, Film=100, Goldenrod=1055, Hawks=908),
}
NETS = [
    "karate_club_graph",
    "davis_southern_women_graph",
    "florentine_families_graph",
    "les_miserables_graph",
]
ARTIFACTS = "proposals plans retry recovery challenge challenges learned laws protocol combined combined_protocol episode result repair".split()


def sealed():
    check_old()
    docs = (
        list(ROOT31.glob("*.py"))
        + [ROOT31 / (k + ".json") for k in ARTIFACTS]
        + [PAIRS / "next_lock.json", PAIRS / "paired.json"]
    )
    return {
        p.relative_to(ROOT31.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(docs)
    }


class Cut(Bits):
    """Each objective call returns the negative size of an unweighted cut."""

    def __init__(self, name, shuffle):
        g = getattr(nx, name)()
        self.d = len(g)
        order = list(sorted(g))
        Random(shuffle).shuffle(order)
        ids = {x: i for i, x in enumerate(order)}
        self.edges = [(ids[u], ids[v]) for u, v in g.edges]
        self.reset()

    def reset(self):
        self.n = 0

    def buy(self, x):
        self.n += 1
        z = [5 if t >= 0 else -5 for t in x]
        return -sum(z[i] != z[j] for i, j in self.edges), z

    def finish(self, paid):
        if len(paid) != 18 or self.n != 18:
            raise ValueError("graph budget")
        return min(y for y, _ in paid) / len(self.edges)


def suites(tag, data, off):
    def batch(name, seed, rev, make):
        out = []
        for change, delta in [(False, 0), (False, 1), (True, 1)]:
            task = make(change)
            d = task.X.shape[1] if tag == "tables" else task.d if tag != "bbob" else dim
            out.append((tag, name, off, task, choices(d, seed + delta, off), rev))
        return name, out

    if tag == "tables":
        for i, (name, m) in enumerate(data.items()):
            for j in range(4):
                sign = 1 if j % 2 else -1
                yield batch(
                    name,
                    3260000 + 100 * i + 2 * j,
                    j > 1,
                    lambda change: Table(m, -sign if change else sign),
                )
    elif tag == "graphs":
        for i, name in enumerate(NETS):
            for j in range(8):
                seed = 3270000 + 100 * i + 2 * j
                yield batch(
                    name,
                    seed,
                    bool(j % 2),
                    lambda change: Cut(name, seed + int(change)),
                )
    else:
        ids, ctor, dims, first = (
            (FIDS, Bits, (36, 64), 41)
            if tag == "bits"
            else (range(1, 25), Black, (6, 12), 51)
        )
        for i, dim, j in product(ids, dims, range(4)):
            seed = 3280000 + i * 1000 + dim * 10 + 2 * j
            yield batch(
                str(i),
                seed,
                j >= 2,
                lambda change: ctor(i, dim, first + (j ^ int(change))),
            )


@lru_cache(None)
def candidate():
    return read(ROOT31 / "repair.json")["selected"]


@lru_cache(None)
def challenge_fn():
    results = read(ROOT31 / "challenges.json")
    probe = next(k for k, v in results.items() if v.get("location") or v.get("score"))
    return decode(read(ROOT31 / "challenge.json")[probe]["text"], "counter")


def prefix(r, prior):
    paid, _ = start(r[3], r[4], r[5])
    return ([rankvec(x) for y, x in paid], [scalar(y) for y, x in paid], *prior)


def decision(x):
    base, previous = baseline(x)
    model = candidate()
    key = sig(model["keys"], x)
    a = route(model, x, base)
    X, Y, u, s = x
    loc, score = interpret(challenge_fn(), *x)
    choices = dict(
        learned=a,
        strict=base,
        previous=previous,
        raw=value("job02", x),
        no_splits=2,
        remove_local=0 if a == 3 else a,
        **{k: i for i, k in enumerate(LABELS)}
    )
    for k, p in read_plans().items():
        choices["first_" + k] = route(p, x, base)
    # Change just the router's input, keep the actual record available to the arm.
    for name, h in (
        ("hide_location", (loc, s)),
        ("hide_score", (u, score)),
        ("negative", (loc, score)),
    ):
        z = (X, Y, *h)
        choices[name] = route(
            model,
            z,
            (
                baseline(z)[0]
                if not model["leaves"] or sig(model["keys"], z) not in model["leaves"]
                else base
            ),
        )
    return choices, key


@lru_cache(None)
def read_plans():
    if read(ROOT31 / "repair.json")["no_splits"]["policy"]["leaves"] != {"[]": 2}:
        raise ValueError("ablation changed")
    return read(ROOT31 / "learned.json")["policies"]


def summarize(records):
    res = meanrow([r["scores"] for r in records])
    for k in ["strict", "learned", "first_no_check"]:
        c = Counter()
        for r in records:
            s = r["scores"]
            c[LABELS[r["moves"][k]]] += 1
            v = diff(s["verify"], s["forget"])
            c["missed_better_verify"] += int(diff(s["verify"], s[k]) == 1 and v == 1)
            c["bad_verify"] += int(v == -1 and r["moves"][k] == 2)
            c["changed_from_strict"] += int(r["moves"][k] != r["moves"]["strict"])
        res[k] = c
    res["ablations"] = {
        k: sum(r["moves"][k] != r["moves"]["learned"] for r in records)
        for k in [
            "negative",
            "hide_location",
            "hide_score",
            "remove_local",
            "first_no_check",
            "no_splits",
        ]
    }
    return res


def bench(tag, xy, off):
    f = policies()[0]
    examples = []
    facts = Counter()
    for name, b in suites(tag, xy, off):
        prior = execute30(f, b[0])["memory"]
        twins = []
        for state, r in zip(["stable", "shifted"], b[1:]):
            x = prefix(r, prior)
            moves, key = decision(x)
            actual, v = scenario(f, prior, r, False)
            if x != actual:
                raise ValueError("prefix drift")
            scores = {k: v[a] for k, a in moves.items()}
            a = moves["learned"]
            if a != 3 and diff(
                roll(f, r, prior, ["", a, a])["loss"], scores["learned"]
            ):
                raise ValueError("off-policy drift")
            for k in ("original", "near", "far", "equal", "chosen", "unconditional"):
                scores[k] = solve(k, r[3], r[5], off, r[4])[0]
            best = {i for i, h in enumerate(v) if diff(h, min(v)) == 0}
            twins.append((x, key, a, best, diff(v[2], v[0])))
            examples.append(dict(world=state, name=name, scores=scores, moves=moves))
        (x, k, a, y, z), (q, j, d, w, b) = twins
        conflict = y.isdisjoint(w)
        facts.update(
            pairs=1,
            changed=int(d != a),
            opposite=int(z * b < 0),
            disjoint=int(conflict),
            same_code_disjoint=int(conflict and k == j),
            same_input_disjoint=int(conflict and x == q),
        )
    stats = dict(twins=facts, all=summarize(examples))
    for key in ["stable", "shifted"]:
        stats[key] = summarize([e for e in examples if e["world"] == key])
    fields = sorted({e["name"] for e in examples})
    stats["families"] = {
        k: summarize([e for e in examples if e["name"] == k]) for k in fields
    }
    stats["deltas"] = [
        (
            r["name"],
            r["world"],
            r["moves"]["learned"],
            {k: diff(r["scores"]["learned"], s) for k, s in r["scores"].items()},
        )
        for r in examples
    ]
    print(tag, off, facts, stats["all"]["new_vs"], flush=True)
    return stats


def blind(tag, cache):
    if tag not in DOMAINS or sealed() != read(ROOT31 / "freeze.json"):
        raise ValueError("changed precommit")
    out = {}
    dest = ROOT31 / (tag + ".json")
    xy = {}
    if tag == "tables":
        out["sources"], xy = tables(
            cache, SOURCES, read(dest)["sources"] if dest.exists() else {}
        )
    for off in (False, True):
        out[str(off)] = bench(tag, xy, off)
    put(dest, out)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT31 / "freeze.json", sealed())
    else:
        blind(sys.argv[1], Path(sys.argv[2]))
