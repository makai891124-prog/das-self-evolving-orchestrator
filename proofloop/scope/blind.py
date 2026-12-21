"""New inputs are opened only after the local route and scope records have been sealed."""

from .train import *

CITIES36 = [
    {
        "pr264": "b806ed18358bfa2ed8761d55cb47c6cb4ad50630",
        "rat195": "1ebe172f76285c24eb07a522ce3a94cffeab32e2",
        "gil262": "cfcb15c3b785b51c5d1957916958971e0540e5ac",
        "bier127": "60523813e9b14e7de2fdcd5bd8ebbf6f07ac96fa",
    },
    {
        "a280": "40e506c8e72dd23cb3d2698fd864ee0137bd06f4",
        "lin318": "2f4fd2d8e433c995a48a3749948222b44f462668",
        "pr299": "5d1465fca401f23d27b0ac5ffca6aa81a3b6c65f",
        "tsp225": "76340cd655e09a5cca74e02829ebfbea9d6af33a",
    },
]
GRAPHS36 = [
    {
        "regular36": lambda: nx.random_regular_graph(3, 36, seed=36201),
        "islands64": lambda: nx.connected_caveman_graph(8, 8),
        "frucht12": nx.frucht_graph,
        "pappus18": nx.pappus_graph,
    },
    {
        "islands36": lambda: nx.connected_caveman_graph(6, 6),
        "regular64": lambda: nx.random_regular_graph(5, 64, seed=36202),
        "chvatal12": nx.chvatal_graph,
        "solid12": nx.icosahedral_graph,
    },
]
ARCHIVE36 = "replay advice ideas cycles revisions repair judges counter compiled router stages rounds".split()


def seal36():
    verify()
    files = (
        list(HERE.glob("*.py"))
        + [HERE / (k + ".json") for k in ARCHIVE36]
        + [
            HERE / "protocol.md",
            BASE.parent / "speedseal35.json",
            BASE.parent / "predict35.py",
            BASE.parent / "review35.json",
        ]
    )
    for tag in TAGS:
        files.extend(BASE / (k + tag + ".json") for k in ["", "words_", "skip_"])
    files.append(BASE / "skip.json")
    return {
        p.relative_to(BASE.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def fresh36(tag, batch, off, cache):
    ctor = v34.rt.Bits

    def resized(k, n, i):
        return ctor(k, {81: 36, 121: 64}[n], i)

    with override.multiple(
        v34, CITIES=CITIES36[batch - 10], GRAPHS=GRAPHS36[batch - 10]
    ), override.object(v34.rt, "Bits", resized):
        yield from v34.fresh(tag, batch, off, cache)


def duel(f, r, e, p, raw, weights, stages):
    # Record the prediction before either solver is evaluated.
    a, x = context(r, p)
    votes = {k: route(weights, x, k) for k in HEADS}
    old = [route(q, x) for q in stages]
    votes["type"] = r[0] == "bits"
    ref = v34.roll(f, r, p, ["", a, a])["loss"]
    if apply(f, r, p, a, "stay") != ref:
        raise ValueError("v31")
    alt = apply(f, r, p, a, "change4")
    pair = [ref, alt]
    ours = pair[votes["joint"]]
    s = v34.old_strategy()
    o = v34.old
    v = o.incumbent(o.visible(o.screen(r), raw))
    w = o.pick(s, o.observe(o.visible(o.screen(r), raw)), v)
    control = dict(
        v31=ref,
        v32=play(f, r, raw, 0, True)[2],
        v33=o.replay(f, r, raw, w),
        v34=apply(f, r, p, a, "mutate0"),
        v35=alt,
    )
    control.update({k: pair[val] for k, val in votes.items() if k != "joint"})
    fixed = {k: v34.solve(k, r[3], r[5], r[2], r[4])[0] for k in v34.RIVALS}
    extra = {k: v34.solve(k, e[3], e[5], e[2], e[4])[0] for k in v34.RIVALS}
    return dict(
        picks=[int(v) for v in votes.values()],
        earlier=[diff(pair[b], ref) for b in old],
        effect=diff(alt, ref),
        delta={k: diff(ours, y) for k, y in {**control, **fixed}.items()},
        restart={k: diff(ours, min(y, extra[k])) for k, y in fixed.items()},
    )


def monitor(rows, n, weights):
    c = Counter(eligible=n, ties=len(rows))
    examples = {}
    records = []
    order = weights["order"]
    for r in rows:
        h = r["n"]

        def keep(key):
            c[key] += 1
            if key not in examples:
                examples[key] = r["loc"]

        cost, yes = bill(r, order["whole"])
        if yes:
            keep("opened")
        if r["base"]:
            keep("temporary")
        if any(m >> (h - 1) & 1 for m, d in r["checks"].values()):
            keep("same_time")
        elif yes:
            keep("needs_new_horizon")
        if any(m and not m >> (d - 1) for m, d in r["checks"].values()):
            keep("split_then_tied")
        if any(m and not m & ((1 << h) - 1) for m, d in r["checks"].values()):
            keep("first_late")
        if any(m and (m & -m).bit_length() > 3 for m, d in r["checks"].values()):
            keep("beyond_three")
        c["all_calls"] += sum(2 * d for m, d in r["checks"].values())
        c["ordered"] += cost
        c["direct"] += bill(r, list(menu()))[0]
        c["reverse"] += bill(r, list(reversed(menu())))[0]
        s = alarm(weights, r)
        for name, pay in [("zero", s > 0), ("calibrated", s >= weights["threshold"])]:
            c[name + "_calls"] += cost * pay
            c[name + "_tests"] += pay
            c[name + "_misread"] += int(not pay and yes)
            c[name + "_waste"] += int(pay and not yes)
        for name, seq in [
            ("old", list(restore())),
            ("proposals", list(streams())),
            ("front", order["front"]),
        ]:
            q, v = bill(r, seq)
            c[name + "_calls"] += q
            c[name + "_miss"] += int(yes and not v)
        z = r["extra"]
        c["shadow_calls"] += 2 * (h + z["limit"])
        if not yes:
            motion = bool(z["shift"] >> (h - 1))
            delay = bool(z["delay"] >> (z["limit"] - 1))
            if motion:
                keep("new_action")
            if delay:
                keep("new_delay")
            if motion or delay:
                keep("outside")
        records.append(
            dict(
                loc=r["loc"],
                n=h,
                alarm=s,
                base=r["base"],
                results=[m for m, d in r["checks"].values()],
                shadow=z,
            )
        )
    return dict(counts=c, examples=examples, log=records)


def panel(tag, cache):
    if seal36() != read(HERE / "freeze.json"):
        raise ValueError("seal changed")
    weights = read(HERE / "router.json")
    stages = read(HERE / "stages.json")
    f = policies()[0]
    report = {}
    for batch, off in product([10, 11], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        rows = []
        for family, u, h, series, extra in fresh36(tag, batch, off, cache):
            p = play(f, h, None, 0, False)[0]
            raw = play(f, h, None, 0, True)[0]
            for c, g in enumerate(series):
                for t, r in enumerate(g):
                    v = duel(f, r, extra[c][t], p, raw, weights, stages)
                    rows.append(dict(t=t, u=u, family=family, c=c, **v))
        count, tests = cohort(tag, batch, off, cache, fresh36, True)
        review = monitor(tests, count, weights)
        report[key] = dict(summary=v34.summarize(rows), scope=review, records=rows)
        print(
            tag,
            key,
            report[key]["summary"]["point"]["v31"],
            review["counts"]["opened"],
            flush=True,
        )
    put(HERE / (tag + ".json"), report)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "freeze.json", seal36())
    else:
        panel(sys.argv[1], Path(sys.argv[2]))
