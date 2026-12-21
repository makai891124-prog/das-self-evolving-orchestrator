"""Out-of-sample intervention, conditional recheck and geometry audit."""

from .route import *
import numpy as np

CITIES = [
    dict(
        pr439="f8de5444c6257b2da32d57c75ca5192817185c8f",
        ts225="e48e1bbfe6fd195c717950fc98bd31fbba3e7bcb",
        u159="c4de956d7839a4c25367556ca5cc5dfadb2edbf3",
    ),
    dict(
        fl417="ccdd451000893ce4025ad8407db91b109c47722f",
        pcb442="2b74de77ffaadc5b56401a631852772d9b3743ae",
        rd400="2ee965dccec4f5fd7b65c72be2b18f9c7b5d35a8",
    ),
]
NETS = [
    dict(
        rook25=lambda: nx.line_graph(nx.complete_bipartite_graph(5, 5)),
        grid100=lambda: nx.grid_2d_graph(10, 10),
        wind25=lambda: nx.windmill_graph(6, 5),
        ring100=lambda: nx.circulant_graph(100, [1, 5, 24]),
    ),
    dict(
        wheel25=lambda: nx.wheel_graph(25),
        bip100=lambda: nx.complete_bipartite_graph(40, 60),
        diamond25=lambda: nx.complete_multipartite_graph(5, 8, 12),
        block100=lambda: nx.stochastic_block_model(
            [50, 50], [[0.11, 0.02], [0.02, 0.15]], seed=3721
        ),
    ),
]


def fresh(tag, batch, off, cache):
    rt = v34.rt
    nets = NETS[batch - 20]
    if tag == "routes":
        with override.dict(rt.tasks32.FILES, CITIES[batch - 20], clear=True):
            families = list(rt.tasks32.load_tours(cache))
    elif tag == "cuts":
        families = [(k, None) for k in nets]
    else:
        families = [(k, None) for k in range(1, 26 if tag == "bits" else 25)]
    for i, (k, pts) in enumerate(families):
        for u in range({"cuts": 3, "routes": 4}.get(tag, 2)):
            seed = (
                38800000 + batch * 300000 + TAGS.index(tag) * 40000 + 200 * i + u * 30
            )

            def make(c):
                ins = 1300 + batch * 10 + 2 * u + c
                if tag == "routes":
                    return rt.Tour(pts, seed + c)
                if tag == "cuts":
                    with override.object(nx, k, nets[k], create=True):
                        return rt.Cut(k, seed + c)
                if tag == "bits":
                    return rt.Bits(k, [25, 100][u], ins)
                return rt.Black(k, [3, 8][u], ins)

            objects = [make(0), make(1)]

            def task(c, t):
                d = objects[c].d if tag != "bbob" else [3, 8][u]
                return (
                    tag,
                    str(k),
                    off,
                    objects[c],
                    v34.choices(d, seed + t, off),
                    bool(t % 2),
                )

            yield str(k), u, task(0, 0), [
                [task(c, t + 1) for t in range(4)] for c in [0, 1]
            ], [[task(c, t + 11) for t in range(4)] for c in [0, 1]]


def serve(f, r, p, model):
    task = r[3]
    paid = start(task, r[4], r[5])[0]
    X, Y = [rankvec(x) for y, x in paid], [v34.scalar(y) for y, x in paid]
    a = v34.plan((X, Y, *p))["v31"]
    features = {**sensor(X, Y, a), **learned(X, Y)}
    names = model["names"]
    n = len(names)
    wait = weights(model["timing"], features) > 0
    state = p if a == 1 else []
    for t in range(17):
        loss, x = paid[t]
        state, q, _ = step(f, rankvec(x), v34.scalar(loss), t, state)
        if t < 13:
            continue
        if t == 13 and a == 2:
            q = [z / 200 for z in p[0]]
        if t == 13 + int(wait):
            i = (
                rank_vote(model["after"], enrich(features, info), n)
                if wait
                else rank_vote(model["now"], features, n)
            )
            q = apply_edit(operation(names[i]), q, min(paid, key=lambda v: v[0])[1], x)
        y, z = task.buy(q)
        if t == 13:
            info = outcome(paid, y, z)
        paid.append((y, z))
    return task.finish(paid), i + n * wait


def metric(data):
    charts = np.array([v for v, w in data], dtype=np.int64)
    credit = np.array([w for v, w in data], dtype=np.int64)
    den = 48**2 - (charts**2).sum(axis=1)
    assert min(den) > 0

    def pick(query):
        d = ((charts - query) ** 2).sum(axis=1)

        def vote(z):
            return int(credit[z.argsort(kind="stable")[:15]].sum(axis=0).argmax())

        return vote(d), vote(d / den)

    return pick


def trial(f, r, e, p, old, snapshots, vote):
    model = snapshots[-1]
    ours, pick = serve(f, r, p, model)
    names = model["names"]
    a, x, vec, z, (early, late) = preparation(f, r, p, names)
    pair = early + late
    heads = play_heads(model, x, z)
    if heads["main"] != pick or pair[pick] != ours:
        raise ValueError("shadow leak")
    if early[0] != v34.roll(f, r, p, ["", a, a])["loss"] or early[1] != apply(
        f, r, p, a, "change4"
    ):
        raise ValueError("baseline")
    flat, ball = vote(vec)
    control = dict(
        v31=early[0],
        v35=early[1],
        v36=early[stream.route(old, {"joint": x})],
        type=early[r[0] == "bits"],
        flat=early[flat],
        ball=early[ball],
    )
    control.update({k: pair[i] for k, i in heads.items() if k != "main"})
    control["restrict_now_or_later"] = (
        late[rank_vote(model["after"], enrich(x, z), 2)]
        if pick >= len(names)
        else early[rank_vote(model["now"], x, 2)]
    )
    fixed = {k: v34.solve(k, r[3], r[5], r[2], r[4])[0] for k in v34.RIVALS}
    extra = {k: v34.solve(k, e[3], e[5], e[2], e[4])[0] for k in v34.RIVALS}
    snapshots = [play_heads(m, x, z)["main"] for m in snapshots]
    return dict(
        pick=pick,
        heads=heads,
        stages=[diff(pair[j], early[0]) for j in snapshots],
        probes=[flat, ball],
        geometry=diff(early[ball], early[flat]),
        wait_info=diff(control["always_wait"], control["masked_wait"]),
        arms=[diff(v, early[0]) for v in pair],
        delta={k: diff(ours, y) for k, y in {**control, **fixed}.items()},
        restart={k: diff(ours, min(y, extra[k])) for k, y in fixed.items()},
    )


def signature(row):
    return (row["n"], row["sub"] & 63, *row["ranks"])


def induce():
    # For each observed prefix, find the cheapest continuation never contradicted in development.
    rows = [
        row
        for tag in TAGS
        for seq in read(ROOT37 / ("prior_" + tag + ".json")).values()
        for row in seq
    ]
    groups = {}
    for r in rows:
        good = {j for j, b in enumerate(r["grid"]) if b == r["grid"][-1]}
        groups.setdefault(signature(r), set(range(4))).intersection_update(good)
    return {k: min(s) for k, s in groups.items()}


def audit(rows, rules):
    c = summary(rows)
    for row in rows:
        j = rules.get(signature(row), 3)
        y = row["grid"]
        row["chosen"] = j
        c.update(
            adaptive_calls=[12, 16, 24, 28][j],
            direct_calls=16,
            wrong=int(y[j] != y[3]),
            unseen=int(signature(row) not in rules),
        )
        c["choice" + str(j)] += 1
    return c


def seal37():
    check()
    files = list(ROOT37.glob("*.py")) + [ROOT37 / "protocol.md"]
    files.extend(
        ROOT37 / (k + ".json")
        for k in [
            "weights",
            "advice",
            "ideas",
            "checks",
            "cycles",
            "repairs",
            *("prior_" + tag for tag in TAGS),
        ]
    )
    files.extend(
        SRC / k
        for k in [
            "stream_pin.json",
            "review36.json",
            "pare_words.py",
            "pare_transfer.py",
            "pared_results.json",
            "scope/router.json",
            *("pared_" + tag + ".json" for tag in TAGS),
        ]
    )
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def panel(tag, cache):
    if seal37() != read(ROOT37 / "freeze.json"):
        raise ValueError("changed")
    cache.mkdir(exist_ok=True, parents=True)
    trained = read(ROOT37 / "weights.json")
    prior = read(HERE / "router.json")
    f = policies()[0]
    rules = induce()
    vote = metric(trained["landmarks"])
    report = {}
    for batch, off in product([20, 21], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        rows = []
        for family, u, h, series, extra in fresh(tag, batch, off, cache):
            p = play(f, h, None, 0, False)[0]
            for c, g in enumerate(series):
                for t, r in enumerate(g):
                    v = trial(f, r, extra[c][t], p, prior, trained["snapshots"], vote)
                    rows.append(dict(t=t, u=u, family=family, c=c, **v))
        grid = list(collect_pairs(tag, batch, off, cache, fresh))
        stats = audit(grid, rules)
        report[key] = dict(
            summary=v34.summarize(rows), counts=stats, grid=grid, records=rows
        )
        print(tag, key, report[key]["summary"]["point"]["v31"], stats, flush=True)
    put(ROOT37 / (tag + ".json"), report)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT37 / "freeze.json", seal37())
    else:
        panel(sys.argv[1], Path(sys.argv[2]))
