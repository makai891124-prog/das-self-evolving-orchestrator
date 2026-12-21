"""Paired scores, counterexamples and disagreements with a proposed preservation rule."""

from .options.blind import *
from .account33 import total


def summarize(blocks):
    acc = Counter()
    rows = []
    for b in blocks:
        acc.update(b["counts"])
        rows.extend(b["records"])
    score = total([b["summary"] for b in blocks])
    count = v34.old.count
    m = len(shortlist())
    return dict(
        solver=score,
        grid=acc,
        choices=Counter(str(r["pick"]) for r in rows),
        delayed=sum(r["pick"] >= m for r in rows),
        info=count(r["wait_info"] for r in rows),
        geometry=count(r["geometry"] for r in rows),
        metric_changes=sum(r["probes"][0] != r["probes"][1] for r in rows),
        stages=[count(r["stages"][i] for r in rows) for i in range(4)],
        arms=[count(r["arms"][i] for r in rows) for i in range(2 * m)],
    )


def passed(s):
    return all(
        s["solver"]["point"][k][0] > s["solver"]["point"][k][1]
        for k in ["v36", "restrict_now_or_later", "type"]
    )


def review(cache):
    assert seal37() == read(ROOT37 / "freeze.json")
    records = {tag: read(ROOT37 / (tag + ".json")) for tag in TAGS}
    all_data = summarize([b for v in records.values() for b in v.values()])
    panels = {k: summarize([records[t][k] for t in TAGS]) for k in records[TAGS[0]]}
    domains = {t: summarize(list(v.values())) for t, v in records.items()}
    acceptances = {}
    votes = read(ROOT37 / "checks.json")["eligible"]
    assert votes == ["law4"]
    fn = decode(read(ROOT37 / "repairs.json")[votes[0]]["text"], "keep")
    names = shortlist()
    labels = [when + k for when in ("now_", "later_") for k in names] + [
        "router_vs_v36"
    ]
    model = read(ROOT37 / "weights.json")["snapshots"][-1]
    old = read(HERE / "router.json")

    def train_votes(tag):
        out = []
        for seq in read(cache / ("features_" + tag + ".json")).values():
            for d in seq:
                i = play_heads(model, d["x"], d["probe"])["main"]
                j = int(stream.route(old, {"joint": d["x"]}))
                a = d["outcomes"]
                out.append([x[0] for x in a] + [a[i][j]])
        return out

    def vote(rows):
        ans = {}
        for i, key in enumerate(labels):
            results = [v34.old.count(r[i] for r in seq) for seq in rows]
            W, L, _ = map(list, zip(*results))
            ans[key] = dict(
                keep=accept(fn, W, L), net=[w - l for w, l in zip(W, L, strict=True)]
            )
        return ans

    acceptances["fitted"] = vote([train_votes(t) for t in TAGS])
    harms = []
    mistakes = []
    for key in panels:
        v = vote(
            [
                [r["arms"] + [r["delta"]["v36"]] for r in records[t][key]["records"]]
                for t in TAGS
            ]
        )
        acceptances[key] = v
        for name, s in v.items():
            if s["keep"] and min(s["net"]) < 0:
                harms.append([key, name])
        for tag in TAGS:
            for r in records[tag][key]["grid"]:
                if r["grid"][r["chosen"]] != r["grid"][3]:
                    mistakes.append([key, tag, r])
    unstable = [
        k for k in labels if len({v[k]["keep"] for v in acceptances.values()}) > 1
    ]
    promote = all(passed(v) for v in panels.values()) and all(
        v["solver"]["point"][k][0] >= v["solver"]["point"][k][1]
        for v in domains.values()
        for k in ["v36", "restrict_now_or_later", "type"]
    )
    grid = all_data["grid"]
    prior = summary(
        [
            r
            for t in TAGS
            for rows in read(ROOT37 / ("prior_" + t + ".json")).values()
            for r in rows
        ]
    )
    assert len(mistakes) == grid["wrong"]
    return dict(
        all=all_data,
        domains=domains,
        panels=panels,
        history=prior,
        options=names,
        domain_order=TAGS,
        acceptance=acceptances,
        unstable=unstable,
        domain_harm=harms,
        mistakes=mistakes,
        solver_pass=promote,
        exact_pass=not mistakes and grid["adaptive_calls"] <= grid["direct_calls"],
    )


if __name__ == "__main__":
    review_data = review(Path(sys.argv[1]))
    put(SRC / "review37.json", review_data)
    print(
        review_data["all"]["solver"]["point"],
        review_data["solver_pass"],
        review_data["exact_pass"],
    )
