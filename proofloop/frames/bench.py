"""Two decisions are separate. A policy may consume history or fund its acquisition."""

from .tasks import *
from .compose import *
from .tasks import PANELS
from collections import Counter, defaultdict

DOCS = "advice assessment code composition dimensions display_test display ordered orientation policy responses revise roles rounds search_results search validator".split()
FIXED = ["original", "near", "equal", "far", "unconditional"]
PAST = ("verify", "forget", "reuse", "local")
BUDGETS = (0, 1, 2, 4)


def lock():
    if seal() != read(HERE / "seal.json"):
        raise ValueError("v31 changed")
    paths = (
        list(ROOT32.glob("*.py"))
        + [ROOT32 / (k + ".json") for k in DOCS]
        + [HERE / "seal.json", ROOT31 / "freeze.json"]
    )
    return {
        p.relative_to(ROOT32.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(paths)
    }


@lru_cache(None)
def strategies():
    d = read(ROOT32 / "ordered.json")["selected"]
    return dict(
        learned=d["new"]["policy"],
        without_rotation=d["slot"]["policy"],
        position=read(ROOT32 / "policy.json")["selected"]["new"]["policy"],
    )


def plan(x):
    X, Y, u, s = x
    z = Y + [s]
    prev, old = baseline(x)
    moves = {k: act(m, z) for k, m in strategies().items()}
    moves.update(v31=route(candidate(), x, prev), v30=prev, earlier=old)
    return moves


def interventions(x, moves):
    X, Y, u, s = x
    z = Y + [s]
    code = ops()[0]
    canonical = operators()[0]
    v = transform(canonical, transform(code, z))
    if v != sorted(order(z)[:-1]) + order(z)[-1:]:
        raise ValueError("bad observed representation")
    changes = Counter()
    trial = dict(
        positive=[q - min(z) + 1 for q in z],
        negative=[q - max(z) - 1 for q in z],
        curved=[q * 3 + abs(q) + 192 for q in z],
        display=permute(z, 96),
        coarse=[q // 1000 for q in z],
        inverted=[-q for q in z],
    )
    for key, y in trial.items():
        c = transform(canonical, transform(code, y))
        changes[key + "_code"] += int(c != v)
        changes[key + "_action"] += int(
            act(strategies()["learned"], y) != moves["learned"]
        )
        if key in ("positive", "negative", "curved", "display") and c != v:
            raise ValueError("recoding")
        if key == "display":
            changes["pos_flip"] += int(
                act(strategies()["position"], y) != moves["position"]
            )
    return changes


def fixed(r):
    return {k: solve(k, r[3], r[5], r[2], r[4])[0] for k in FIXED}


def eval_row(f, prior, r, restart, regime, t):
    x = prefix(r, prior)
    moves = plan(x)
    audit = interventions(x, moves)
    actual, v = scenario(f, prior, r, False)
    if x != actual:
        raise ValueError("prefix changed")
    a = moves["learned"]
    if a == 3 or diff(roll(f, r, prior, ["", a, a])["loss"], v[a]):
        raise ValueError("off-policy")
    scores = {**dict(zip(LABELS, v)), **{k: v[z] for k, z in moves.items()}, **fixed(r)}
    other = fixed(restart)
    other["forget"] = execute30(f, restart)["loss"]
    delta = {k: diff(scores["learned"], s) for k, s in scores.items()}
    # Never feed the result, rival or price to the current-world router.
    plus = {k: diff(scores["learned"], min(scores[k], s)) for k, s in other.items()}
    # Negative control, change only the opponent and never the actual policy.
    arms = order([round(-x * 10**6) for x in v])
    u = arms[a]
    z = [u, u, min(arms), max(arms), 18, 18]
    foil = transform(ops()[1], z)
    if foil != [u, u, max(arms), min(arms), 18, 18]:
        raise ValueError("foil drift")
    audit["rival_only"] += int(foil != z)
    audit["spurious_margin"] += int(foil[1] - foil[3] > foil[0] - foil[2])
    audit["admitted_rival"] += int(gate(*foil))
    # Candidate charging two batches vs a single one. Preserve only the order of results.
    d = delta["near"]
    audit["unmatched_paid_wins"] += int(d == 1)
    audit["admitted_unmatched"] += int(gate(10, 10 + d, 9, 12, 18, 36))
    for k, j in delta.items():
        if (
            int(gate(11, 11 + j, 15, 3, 18, 18)) - int(gate(11 + j, 11, 3, 15, 18, 18))
            != j
        ):
            raise ValueError("matched judgment")
    return dict(
        round=t, changed=regime, moves=moves, delta=delta, extra=plus, audit=audit
    )


def tabulate(rows32):
    def tally(key, period):
        d = Counter(
            r["extra"][key] if period and r["round"] % period == 0 else r["delta"][key]
            for r in rows32
        )
        return [d[1], d[-1], d[0]]

    res = dict(
        n=len(rows32),
        audit=sum((r["audit"] for r in rows32), Counter()),
        moves=Counter(LABELS[r["moves"]["learned"]] for r in rows32),
    )
    for h in BUDGETS:
        if h and sum(int(r["round"] % h == 0) for r in rows32) * h != len(rows32):
            raise ValueError("restart count")
        res[str(h)] = {k: tally(k, h) for k in rows32[0]["extra" if h else "delta"]}
    return res


def panel32(tag, cache):
    if tag not in PANELS or lock() != read(ROOT32 / "freeze.json"):
        raise ValueError("invalid freeze")
    f = policies()[0]
    out = {}
    for off in (False, True):
        traces = []
        for name, v, regime, h, b, e in schedule(tag, cache, off):
            prior = execute30(f, h)["memory"]
            for t, (r, extra) in enumerate(zip(b, e, strict=True)):
                trace = eval_row(f, prior, r, extra, regime, t)
                trace.update(problem=name, variant=v)
                traces.append(trace)
        all_data = tabulate(traces)
        print(
            tag,
            off,
            len(traces),
            all_data["0"]["v31"],
            {k: all_data[k]["near"] for k in ["0", "1", "2", "4"]},
            flush=True,
        )
        out[str(off)] = dict(
            all=all_data,
            stable=tabulate([r for r in traces if not r["changed"]]),
            shifted=tabulate([r for r in traces if r["changed"]]),
            records=traces,
        )
    put(ROOT32 / (tag + ".json"), out)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT32 / "freeze.json", lock())
    else:
        panel32(sys.argv[1], Path(sys.argv[2]))
