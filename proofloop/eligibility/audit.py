"""Counterfactual experiments frozen before the two new collections are opened."""

from .learn import (
    gain,
    eligible,
    prior,
    intervention,
    veto,
    arm,
    HERE,
    read,
    put,
    Path,
    sys,
)
from .refute import judge


def pair(book, p, k):
    return tuple(gain(book, p, k))


def decide(stage, review, g):
    vote = not veto(stage["rules"]["veto"], g)
    total = not judge(review["selected"]["text"], list(g))
    return dict(vote=vote, amount=total, joint=vote and total, abstain=False)


def audit_cut(book, relation):
    net = bound = full = used = called = harm = matched = reversed_tables = 0
    domains = {}
    for dom, (name, rows) in enumerate(book.items()):
        early = later = slack = 0
        for i, r in enumerate(rows):
            turns = r["choices"]["visits"]
            curve = r["curves"]
            base = curve["own"]
            alt = curve["knn"]
            if not all(
                z[0] == base[0] and z[0] >= z[1] >= z[2] >= 0 for z in curve.values()
            ):
                raise ValueError("invalid trajectory")
            side = 1 if i < len(rows) // 2 else -1

            # One shared case per pair from boundary.experiment.block.
            def make(n, method, z):
                return [
                    dom,
                    side,
                    i,
                    i % (len(rows) // 2),
                    18,
                    n,
                    method,
                    z[(n - 12) // 3],
                    2 * i + method,
                ]

            if not eligible(relation, make(18, 0, base), make(18, 1, alt)):
                raise ValueError("lost complete pair")
            if eligible(relation, make(turns, 0, base), make(turns, 1, alt)):
                early += base[2] - alt[2]
                used += 1
            else:
                # Both unobserved terminal regrets lie between zero and prefix regret.
                slack += base[0]
            later += base[2] - alt[2]
            if arm(r, "on") == "knn":
                called += 1
                delta = curve[arm(r, "off")][2] - alt[2]
                matched += delta
                harm += int(delta < 0)
        net += early
        full += later
        bound += slack
        if abs(later - early) > slack:
            raise ValueError("completion outside interval")
        reversed_tables += int(early * later < 0)
        domains[name] = [early, slack, later]
    return dict(
        exposed=used,
        total=sum(map(len, book.values())),
        selected=net,
        interval=[net - bound, net + bound],
        restored=full,
        reversals=reversed_tables,
        domains=domains,
        knn=dict(routes=called, net=matched, worse=harm),
    )


def train(folder):
    book, _ = prior(folder)
    doc = read(HERE / "trained.json")
    stage = doc["stages"][-1]
    review = read(HERE / "refuted.json")
    entries = []
    distinct = {}
    for e in stage["experiments"]:
        table = {}
        for ctrl in e["controls"]:
            g = pair(book, e["plan"], ctrl)
            table[ctrl] = dict(votes=decide(stage, review, g), gain=g)
            distinct[g] = 1
        entries.append(dict(plan=e["plan"], challenge=e["adaptive"], controls=table))
    stats = {k: [0, 0, 0] for k in ["vote", "amount", "joint", "abstain"]}
    for g in distinct:
        for i, val in enumerate(g):
            for k, accept in decide(stage, review, g[:i] + g[i + 1 :]).items():
                stats[k][2 if not accept else 0 if val > 0 else 1] += 1
    # Equal reward for a correct approval and cost of an incorrect one.
    selected = max(stats, key=lambda k: stats[k][0] - stats[k][1])
    return dict(
        training=stats,
        selected=selected,
        claims=entries,
        missing=audit_cut(book, doc["relation"]),
    )


def report(book):
    doc = read(HERE / "trained.json")
    stage = doc["stages"][-1]
    review = read(HERE / "refuted.json")
    cfg = read(HERE / "predictions.json")
    entries = []
    unique = {}
    pivots = {}
    for item in cfg["claims"]:
        p = item["plan"]
        effects = {}
        for k, v in item["controls"].items():
            g = gain(book, p, k)
            decisions = decide(stage, review, g)
            effects[k] = dict(gain=g, observed=decisions)
            ident = (tuple(v["gain"]), tuple(g))
            unique[ident] = (v["votes"], decisions)
        key = cfg["selected"]
        entries.append(
            dict(
                plan=p,
                challenge=item["challenge"],
                predicted=all(v["votes"][key] for v in item["controls"].values()),
                observed=all(e["observed"][key] for e in effects.values()),
                effects=effects,
            )
        )
        for k in [
            p[2],
            item["challenge"],
            "random",
            "off",
            "on",
            "knn",
            "field4",
            "own",
        ]:
            pivots.setdefault(tuple(p[:2]), {})[k] = sum(gain(book, p, k))
    facts = {}
    for method in cfg["training"]:
        active = [y for x, y in unique.values() if x[method]]
        facts[method] = dict(
            approved=len(active),
            positive_sum=sum(y["amount"] for y in active),
            majority=sum(y["vote"] for y in active),
            both=sum(y["joint"] for y in active),
            total=len(unique),
        )
    loss = {
        k: sum(r["curves"][arm(r, k)][2] for rows in book.values() for r in rows)
        for k in (
            "on",
            "off",
            "own",
            "random",
            "knn",
            "field0",
            "field4",
            "field10",
            "both",
        )
    }
    # Compare challenge strength for the same submitted interventions.
    hardest = {}
    for kind in (
        "proposal",
        "challenge",
        "random",
        "off",
        "on",
        "knn",
        "field4",
        "own",
    ):
        stats = []
        for e in entries:
            k = (
                e["plan"][2]
                if kind == "proposal"
                else e["challenge"] if kind == "challenge" else kind
            )
            stats.append(pivots[tuple(e["plan"][:2])][k])
        hardest[kind] = dict(net=sum(stats), defeats=sum(x < 0 for x in stats))
    ids = sorted(set(tuple(e["plan"][:2]) for e in entries))
    return dict(
        order=list(book),
        loss=loss,
        censor=audit_cut(book, doc["relation"]),
        tests=entries,
        approvals=facts,
        stress=hardest,
        number_of_policies=len(ids),
    )


if __name__ == "__main__":
    result = train(Path(sys.argv[1]))
    put(HERE / "predictions.json", result)
    print(result["training"], result["selected"])
    print({k: v for k, v in result["missing"].items() if k != "domains"})
