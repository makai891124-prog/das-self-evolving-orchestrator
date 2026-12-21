"""Precommitted interventions, common random designs and end-to-end controls."""

from .learn import *
from .verdict import ballots
from .. import frame_retest as rt
from ..frames.bench import choices, prefix, roll, plan, solve, gate

CITIES = {
    "kroD100": "109e877a88565100e8941c2c4772f5d5c930a0ea",
    "kroE100": "d8b739cb169634a4bfd1f910e835f04bc46a8ab4",
    "pr107": "b03feb6500fc6e47fd489a6f7bcb4aba985d4b38",
    "rd100": "95a004ec816b373260f8cb374778e23de759882c",
}
GRAPHS = (
    "moebius_kantor_graph",
    "octahedral_graph",
    "sedgewick_maze_graph",
    "tetrahedral_graph",
)
RIVALS = ("original", "near", "equal", "unconditional", "forget")
RECORDS = "advice drafts feedback lab lab_exact proposals revisions repairs retry standards judgments learning profiles refined restart revived diagnosis prior_bits prior_bbob prior_cuts prior_routes".split()


def seal():
    if check() != read(ROOT32.parent / "retest32.json"):
        raise ValueError("drift")
    files = [
        *ROOT.glob("*.py"),
        *(ROOT / (k + ".json") for k in RECORDS),
        ROOT.parent / "retest32.json",
    ]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in sorted(files)
    }


def fresh(tag, off, cache):
    if tag == "routes":
        with override.dict(rt.tasks32.FILES, CITIES, clear=True):
            problems = list(rt.tasks32.load_tours(cache))
    elif tag == "cuts":
        problems = [(g, None) for g in GRAPHS]
    else:
        problems = [(n, None) for n in (rt.FIDS if tag == "bits" else range(1, 25))]
    for j, (k, pts) in enumerate(problems):
        for u in range(2 if tag in ("bits", "bbob") else 3):
            seed = 8830000 + 100000 * TAGS.index(tag) + 200 * j + 20 * u

            def task(change, t):
                if tag == "cuts":
                    obj = rt.Cut(k, seed + change)
                elif tag == "routes":
                    obj = rt.Tour(pts, seed + change)
                elif tag == "bits":
                    obj = rt.Bits(k, [48, 80][u], 141 + 2 * u + change)
                else:
                    obj = rt.Black(k, [7, 9][u], 151 + 2 * u + change)
                dim = obj.d if tag != "bbob" else [7, 9][u]
                return tag, str(k), off, obj, choices(dim, seed + t, off), bool(t % 2)

            yield str(k), u, task(0, 0), [
                [task(c, t + 1) for t in range(4)] for c in (0, 1)
            ], [[task(c, t + 11) for t in range(4)] for c in (0, 1)]


def controls(f, r):
    return {
        k: (
            replay(f, r, None, 0)
            if k == "forget"
            else solve(k, r[3], r[5], r[2], r[4])[0]
        )
        for k in RIVALS
    }


def compare(f, r, e, old, quant, rule, direct):
    x = visible(screen(r), old)
    base = incumbent(x)
    features = observe(x)
    a = pick(rule, features, base)
    v = table(f, r, old)
    prev = plan(prefix(r, quant))["v31"]
    actual = v[a]
    ref = roll(f, r, quant, ["", prev, prev])["loss"]
    straight = play(f, r, old, 0, True)[2]
    fixed = controls(f, r)
    extra = controls(f, e)
    if v[0] != fixed["forget"]:
        raise ValueError("forget")
    static = dict(
        v31=ref,
        v32=straight,
        ordinal=v[base],
        direct=v[pick(direct, features, base)],
        reuse=v[1],
        verify=v[2],
        local=v[3],
        **fixed
    )
    d = {k: diff(actual, y) for k, y in static.items()}
    p = {k: diff(actual, min(y, fixed[k])) for k, y in extra.items()}
    # Can the archived comparator ever certify a gain for unchanged outcomes?
    q = order([-y for y in v])
    if gate(q[a], q[a], max(q), min(q), 18, 18) or gate(0, 1, 2, 0, 18, 36):
        raise ValueError("foil")
    return dict(a=a, base=base, old=prev, delta=d, restart=p)


def count(a):
    q = Counter(a)
    return [q[1], q[-1], q[0]]


def summarize(rows):
    point = {k: count(r["delta"][k] for r in rows) for k in rows[0]["delta"]}
    matched = {}
    for h in (1, 2, 4):
        for phase in range(h):
            if sum(r["t"] % h == phase for r in rows) * h != len(rows):
                raise ValueError("schedule")
            matched[str(h) + "_" + str(phase)] = {
                k: count(
                    r["restart" if r["t"] % h == phase else "delta"][k] for r in rows
                )
                for k in RIVALS
            }
    return dict(
        n=len(rows),
        actions=Counter(r["a"] for r in rows),
        overrides=sum(r["a"] != r["base"] for r in rows),
        point=point,
        paid=matched,
    )


def diagnosis(rows, rules):
    prepare(rows)
    changed = [r for r in rows if r["real"]]
    result = {k: audit(changed, v["rule"]) for k, v in rules.items()}
    for n in range(3):
        result["prefix" + str(n)] = audit(changed, dict(checks=n, keys=[]))
    by_edit = {k: describe([r for r in rows if r["edit"] == k]) for k in drafts()[0]}
    codes = {k: audit(changed, dict(checks=0, keys=[k])) for k in probes()}
    return dict(all=describe(rows), by_edit=by_edit, test=result, projections=codes)


def panel(tag, cache):
    if tag not in TAGS or seal() != read(ROOT / "freeze.json"):
        raise ValueError("invalid freeze")
    f = policies()[0]
    learn = read(ROOT / "learning.json")
    rule = learn["policy"]["selected"]["rule"]
    out = {}
    for off in (False, True):
        rows = []
        experiments = []
        for family, u, h, batch, extra in fresh(tag, off, cache):
            old = play(f, h, None, 0, True)[0]
            quant = play(f, h, None, 0, False)[0]
            for c, group in enumerate(batch):
                experiments.extend(
                    contexts(f, old, group[0], group[1], batch[1 - c][1])
                )
                for t, r in enumerate(group):
                    rec = compare(
                        f,
                        r,
                        extra[c][t],
                        old,
                        quant,
                        rule,
                        learn["policy"]["direct"]["rule"],
                    )
                    rec.update(t=t, regime=c, family=family, u=u)
                    rows.append(rec)
        groups = [summarize([r for r in rows if r["regime"] == c]) for c in range(2)]
        z = [q["point"]["v31"] for q in groups]
        out[str(off)] = dict(
            all=summarize(rows),
            stable=groups[0],
            changed=groups[1],
            votes=ballots(z),
            null_votes=ballots([[0, 0, sum(v)] for v in z]),
            counterfactual=diagnosis(experiments, learn["rules"]),
            rows=rows,
        )
        print(tag, off, z, out[str(off)]["all"]["paid"]["4_0"]["near"], flush=True)
    put(ROOT / (tag + ".json"), out)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT / "freeze.json", seal())
    else:
        panel(sys.argv[1], Path(sys.argv[2]))
