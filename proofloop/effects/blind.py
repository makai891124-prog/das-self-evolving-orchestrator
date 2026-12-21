"""No ranking calls have access to the new tables, prices, or outcomes."""

from .switch import *
from time import perf_counter_ns
import numpy as np

FRESH = {
    "objects": (
        "archdata",
        25055101,
        {
            "BACups": 60,
            "Bornholm": 77,
            "Handaxes": 600,
            "Michelsberg": 109,
            "RBGlass1": 105,
            "TRBPottery": 118,
        },
    ),
    "surveys": (
        "fivethirtyeight",
        25072863,
        {
            "airline_safety": 56,
            "bad_drivers": 51,
            "candy_rankings": 85,
            "college_all_ages": 173,
            "drinks": 193,
            "fandango": 146,
        },
    ),
    "measures": (
        "heplots",
        25097904,
        {
            "Adopted": 62,
            "FootHead": 90,
            "Iwasaki_Big_Five": 203,
            "MockJury": 114,
            "Rohwer": 69,
            "VocabGrowth": 64,
        },
    ),
}


def seal():
    if old.freeze() != read(ROOT / "lock.json"):
        raise ValueError("parent changed")
    paths = (
        list(HOME.glob("*.py"))
        + [
            HOME / (k + ".json")
            for k in ("history", "model", "policy", "bare", "isolated", "switch")
        ]
        + [ROOT / (t + ".json") for t in TESTS]
        + [ROOT / "lock.json", ROOT.parent / "observation_credit.json"]
    )
    return {
        p.relative_to(ROOT.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in paths
    }


def probe(P, plan, docs, erase=None):
    z = docs[plan["index"]]
    if erase is not None:
        z = zero(z, erase)
    return rank_observer(plan, perceive(P, plan, z))


def knn(P, labels):
    T = np.array(sum(panels()[:3], []), dtype=np.int32).reshape(-1, 20)
    val = np.array(labels)
    return [
        int(
            val[
                np.argsort(
                    np.abs(T - np.array(pair).ravel()).sum(axis=1), kind="stable"
                )[:5]
            ].sum()
        )
        for pair in P
    ]


def plans(P, off):
    name = "isolated" if off else "policy"
    book = read(HOME / (name + ".json"))
    bare = book if off else read(HOME / "bare.json")
    primary = book["final"]["audited" if off else "best"]
    diag = read(HOME / "switch.json")[name]
    safe = dict(primary, channel=diag["winner"])
    docs = book["docs"]
    ranks = {}
    nanos = {}

    def save(k, fn):
        e.decide.cache_clear()
        start = perf_counter_ns()
        ranks[k] = fn()
        nanos[k] = perf_counter_ns() - start

    # Prior-order control is random because each panel is independently shuffled
    # within program-preserving and program-changing strata during creation.
    save("order", lambda: list(range(len(P), 0, -1)))
    save("knn", lambda: knn(P, book["training"]))
    save(
        "v24",
        lambda: [
            abs(
                risk(OLD["trees"]["unmodified"], a + (1, int(off)))
                - risk(OLD["trees"]["unmodified"], b + (1, int(off)))
            )
            for a, b in P
        ],
    )
    for k in ["prefix", "random"]:
        save(k, lambda: probe(P, book["final"][k], docs))
    save("noModel", lambda: probe(P, bare["final"]["bare"], bare["docs"]))
    save("primary", lambda: probe(P, primary, docs))
    save("robust", lambda: probe(P, safe, docs))

    def direct():
        # Same eight interventions, rank directly by the number of changed purchases.
        seq = script(docs[primary["index"]], primary["word"])
        return [
            sum(x[2][0] != y[2][0] for x, y in zip(run_one(a, seq), run_one(b, seq)))
            for a, b in P
        ]

    save("direct", direct)
    for j in diag["disabled"]:
        save("damaged" + str(j), lambda: probe(P, primary, docs, j))
        save("recovered" + str(j), lambda: probe(P, safe, docs, j))
    for i, z in enumerate(book["logs"]):
        plan = z["choice"]["audited" if off else "best"]
        save("round" + str(i), lambda: probe(P, plan, docs))
    return ranks, nanos


def evaluate(P, ranks, labels):
    out = {}
    y = loss(labels)
    for name, x in ranks.items():
        z = judge(x, y)
        subset = order(x)[: len(P) // 8]
        chosen = [labels[i] for i in subset]

        def metrics(groups):
            trials = [v for r in groups for v in r]
            return dict(
                action=sum(bool(v[0]) for v in trials),
                loss=sum(bool(v[1]) for v in trials),
                net=sum(v[5] for v in trials),
                wins=sum(v[5] > 0 for v in trials),
                harm=sum(v[5] < 0 for v in trials),
                movedPrice=sum(bool(v[2]) for v in trials),
                movedCalls=sum(bool(v[3]) for v in trials),
            )

        z.update(observed=metrics(chosen), selected=subset, byProgram={})
        for flag in [True, False]:
            ix = [i for i in range(len(P)) if (P[i][0][8] == P[i][1][8]) == flag]
            z["byProgram"]["same" if flag else "switch"] = judge(
                [x[i] for i in ix], [y[i] for i in ix]
            )
        out[name] = z
    out["census"] = metrics(labels)
    return out


def execute(tag, cache):
    if read(HOME / "lock.json") != seal():
        raise ValueError("lock changed")
    p = HOME / (tag + ".json")
    prior = read(p) if p.exists() else {}
    P = panels()[3 + list(FRESH).index(tag)]
    forecast = [plans(P, off) for off in (False, True)]
    with patch.dict(PANELS, FRESH):
        groups, clock, info = acquire(tag, cache, prior)
    bank = routes(groups)
    results = {}
    for cap, j, off in product((False, True), (23, 14), (False, True)):
        obs = outcomes(P, bank, cap, j, off)
        out = evaluate(P, forecast[int(off)][0], obs)
        if off and j == 14 and out["census"]["loss"]:
            raise ValueError("aliased control")
        kind = str((cap, j, off))
        results[kind] = out
        print(
            tag,
            kind,
            out["census"]["loss"],
            {k: v["hits"] for k, v in out.items() if k != "census"},
            flush=True,
        )
    put(
        p,
        dict(
            sources=info,
            telemetry=clock,
            times=prior.get("times", [v[1] for v in forecast]),
            jobs=accounting(groups),
            outcomes=results,
            hash=sha256(json.dumps(P).encode()).hexdigest(),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HOME / "lock.json", seal())
    else:
        execute(sys.argv[1], Path(sys.argv[2]))
