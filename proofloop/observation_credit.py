"""Post-hoc credit assignment for the local proposal loop.

Run python -B -m proofloop.observation_credit PREVIOUS PROSPECTIVE
on the two cache directories produced by the v24 workflow.
All training uses the previous streams only. Do not retune on these results.
"""

from .relations.blind import *


def compare(historical, prospective):
    if freeze() != read(ROOT / "lock.json"):
        raise ValueError("changed lock")
    anchors, points = history()
    baseline = set(grid(anchors, 2))
    extra = set(points) - baseline
    dev = {v: () for v in points}
    ids = list(product((False, True), range(6)))
    for tag in NEW:
        b = routes(replay(historical, tag))
        for v, r in matrix(points, b, ids).items():
            dev[v] += r
    failed = {v for v, r in dev.items() if min(r) < 0}
    added = [
        (a, z, support(a, z))
        for a in anchors
        for z in minimal(a, dev, failed)
        if z in extra
    ]
    report = dict(new=len(extra), moved=len(extra & failed), minimal=added)
    policy = read(ROOT / "order.json")
    vs = list(map(tuple, policy["withheld"][0]))
    pred = {}
    for name, used in [("all", points), ("pair", baseline)]:
        obs = {v: dev[v] for v in sorted(used)}
        features, contacts = synthesize(anchors, obs)
        train = {v: r for v, r in obs.items() if unknown(v)}
        report[name] = dict(
            contacts=len(contacts), features=len(features), train=len(train)
        )
        for a, pool in [
            ("unmodified", [f for f in features if f[0] != "response" or not f[2]]),
            ("learned", features),
            ("noModel", [f for f in features if f[0] != "model"]),
        ]:
            tree = fit(train, pool)
            if name == "all" and a != "noModel":
                assert json.loads(json.dumps(tree)) == policy["trees"][a]
            pred[name + a] = {v: risk(tree, v) for v in vs}
            report[name][a] = dict(
                model_read=sum(
                    val for k, val in summary(tree).items() if "'model'" in k
                )
            )
    for key in ["unmodified", "learned"]:
        a, b = pred["all" + key], pred["pair" + key]
        selected = lambda y: set(sorted(vs, key=lambda v: (-y[v], v))[:96])
        report[key] = dict(
            risk_changed=sum(a[v] != b[v] for v in vs),
            replacement=len(selected(a) - selected(b)),
        )
    for tag in TESTS:
        d = read(ROOT / (tag + ".json"))
        groups = [{}, {}]
        for k, info in d["sources"].items():
            rows = read(prospective / (k + ".json"))["rows"]
            local = [[a, b, {j: w[j] for j in e.LOCAL}] for a, b, w in rows]
            for g, part, z in zip(groups, (rows, local), ("trace", "isolated")):
                assert e.hash_of(part) == info[z]
                g[k] = dict(rows=part, telemetry=d["telemetry"][k])
        stats = evaluation(vs, pred, groups)
        for k, res in stats.items():
            for typ in ["learned", "unmodified"]:
                assert d["ordering"][k][typ] == json.loads(json.dumps(res["all" + typ]))
        report[tag] = {
            k: {m: [r["hits"], r["overturned"]] for m, r in z.items()}
            for k, z in stats.items()
            if k.endswith("_all")
        }
    print({k: v for k, v in report.items() if k != "minimal"})
    put(ROOT.parent / "observation_credit.json", report)


if __name__ == "__main__":
    compare(Path(sys.argv[1]), Path(sys.argv[2]))
