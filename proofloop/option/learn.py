"""Discover useful partitions of paid histories. No decision thresholds from prompts."""

from .board import *
from ..effects.source import run_one
from ..ambiguity import recover, swap, verify
from ..decision.blind import extra

DEV = ["objects", "measures", "surveys", "industry", "environment"]


def archival(cache, name):
    doc = read(
        (PREVIOUS if name in DEV[-2:] else HOME.parent / "effects") / (name + ".json")
    )
    full, local = {}, {}
    for k, meta in doc["sources"].items():
        rows = read(cache / (k + ".json"))["rows"]
        for group, tab, version in (
            (full, rows, "trace"),
            (
                local,
                [[a, b, {q: v[q] for q in e.LOCAL}] for a, b, v in rows],
                "isolated",
            ),
        ):
            if e.hash_of(tab) != meta[version]:
                raise ValueError("trace drift")
            group[k] = dict(rows=tab, telemetry=doc["telemetry"][k])
    return full, local


def autopsy(cache):
    receipts = read(HOME.parent / "ambiguity.json")
    tag = "industry"
    witness = max(
        (q for q in receipts[str((tag, False, False))]["records"] if "exchange" in q),
        key=lambda z: z["exchange"][0],
    )
    pair = extra()[0][witness["index"]]
    streams = recover(cache, read(PREVIOUS / (tag + ".json")))[False, 23, False]
    v = verify(pair, streams[witness["rotation"]], witness)
    diag = read(HOME.parent / "instrument.json")
    from ..instrument import diagnostic

    if diagnostic() != diag:
        raise ValueError("instrument drift")
    return dict(
        same_prefix=witness["exchange"][0],
        swapped=v,
        destabilized=[sum(t["flipped"] for t in diag[k]) for k in ("False", "True")],
    )


def proposals(text):
    try:
        arr = json.loads(text.strip().strip(chr(96)).removeprefix("json"))
        if type(arr) != list:
            return []
        return [
            tuple(sorted(set(q)))
            for q in arr[:6]
            if type(q) == list
            and 1 <= len(q) <= 5
            and all(type(j) == int and 0 <= j < len(LABELS) for j in q)
        ]
    except ValueError:
        return []


def form(records, off):
    # Training uses equal calls. The price-capped deployment is a transfer test.
    return [
        [t for job in JOBS for t in tasks(g[off], job, off, False) if t.a != t.b]
        for g in records
    ]


def diagnose(data, policy):
    # Generate one-step deviations on visited histories, including cancelling
    # a planned commitment. Run the later policy on each purchased branch.
    cases = Counter()
    flips = Counter()
    harms = Counter()
    for t in data:
        log = []
        a, b, *_ = run(t, policy, log=log)
        paid = value(t, a, b)
        for i, j, h in log:

            def counter(q):
                u, v = i, j
                while True:
                    l, m = at(t, u, v)
                    if not l and not m:
                        return value(t, u, v)
                    if q < 2:
                        return value(t, u + l * (q == 0), v + m * (q == 1))
                    u += int(q == 2)
                    v += int(q == 3)
                    l, m = at(t, u, v)
                    if not l and not m:
                        return value(t, u, v)
                    q = lookup(policy, u + v, signal(t, u, v, l, m), l, m)

            branch = list(map(counter, range(4)))
            if branch[h] != paid:
                raise ValueError("branch drift")
            best = min(range(4), key=branch.__getitem__)
            cases[h] += 1
            if paid > branch[best]:
                flips[h, best] += 1
                harms[h, best] += paid - branch[best]
    return dict(
        actions=sorted(cases.items()),
        mistakes=[[a, b, n, flips[a, b]] for (a, b), n in harms.most_common(4)],
    )


def evaluate(policy, group):
    live = [run(t, policy) for t in group]
    loss = sum(value(t, z[0], z[1]) for z, t in zip(live, group))
    base = sum(min(t.u[6], t.v[0]) for t in group)
    return dict(
        gain=base - loss,
        calls=sum(a + b for a, b, *_ in live),
        reviews=sum(x[2] for x in live),
        bought=sum(x[4] for x in live),
        changes=sum(x[3] for x in live),
    )


def study(cache, folder=None):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(HOME / "model.json")
    clue = autopsy(cache)
    records = [archival(cache, n) for n in DEV]
    final = {"origin": clue}
    for off in (False, True):
        data = form(records, off)
        boards = lattice(sum(data[:3], []))
        memo = {}

        def fit(axes):
            if axes in memo:
                return memo[axes]
            policy, computed = build(boards, axes)
            measured = sum(value(t, *run(t, policy)[:2]) for g in data[:3] for t in g)
            if computed != measured:
                raise ValueError("training versus inference mismatch")
            score = [evaluate(policy, g) for g in data[3:]]
            r = dict(
                axes=axes,
                valid=score,
                training=measured,
                size=sum(len(q["map"]) for q in policy),
            )
            memo[axes] = r
            return r

        def grade(a):
            scores = a["valid"]
            return (
                min(x["gain"] for x in scores),
                sum(x["gain"] for x in scores),
                -sum(x["reviews"] for x in scores),
                -a["size"],
            )

        def best(keys):
            return max([fit(a) for a in sorted(keys)], key=grade)

        def expand(pool):
            p = set(best(pool)["axes"])
            return {
                tuple(sorted(p ^ {i})) for i in range(len(LABELS)) if len(p ^ {i}) <= 5
            }

        no_model = {()}
        search = {()}
        stages = []
        feedback = ""
        for i in range(3):
            prompt = (
                "An early fixed choice can reverse after an identical prefix of "
                + str(clue["same_prefix"])
                + " events. Clock removal changed "
                + str(clue["destabilized"][int(off)])
                + " earlier decisions. Design observations for learning when to defer spending. "
                "At one of six paid steps actions 0 and 1 permanently spend remaining calls on left or right. 2 and 3 purchase a single left or right result, then reconsider. The learner compares all actions, using spent count and feasibility automatically. Only bought progress is available. Field ids "
                + str(list(enumerate(LABELS)))
                + ". "
                + feedback
                + " Return only JSON, an array of four different arrays, each 1 to 5 field ID integers. Avoid very sparse combinations. No explanation."
            )
            key = ("local" if off else "all") + str(i)
            msg = request(
                folder,
                book,
                key,
                prompt,
                260320 + i + int(off) * 100,
                130,
                0.32 + 0.13 * i,
            )
            offered = proposals(msg)
            search.update(expand(search))
            search.update(offered)
            no_model.update(expand(no_model))
            winner = best(search)
            policy, _ = build(boards, winner["axes"])
            errors = diagnose(data[3 + i % 2], policy)
            feedback = (
                "Current best fields "
                + str(winner["axes"])
                + ". Worst deviations [chosen, better, sum missed, count] "
                + str(errors["mistakes"])
                + ". Design different fields to detect these."
            )
            stages.append(
                dict(
                    proposals=offered,
                    selected=winner,
                    without=best(no_model),
                    exam=errors,
                    candidates=len(search),
                )
            )
            print(
                key,
                len(search),
                offered,
                winner["axes"],
                grade(winner),
                errors,
                flush=True,
            )
        # Equal model-independent ablation plus all earlier stages and irreversible fixed action.
        policies = {
            str(i): build(boards, v["selected"]["axes"])[0]
            for i, v in enumerate(stages)
        }
        for name, axes in [
            ("bare", best(no_model)["axes"]),
            ("clockless", ()),
            (
                "no_feedback",
                best({a for a in search if not set(a) & {2, 3, 4, 5, 6, 11, 12}})[
                    "axes"
                ],
            ),
        ]:
            policies[name] = build(boards, axes)[0]
        final[str(off)] = dict(
            stages=stages,
            policies=policies,
            ranking=sorted(memo.values(), key=grade, reverse=True),
        )
    put(HOME / "model.json", book)
    put(HOME / "trained.json", final)


if __name__ == "__main__":
    study(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
