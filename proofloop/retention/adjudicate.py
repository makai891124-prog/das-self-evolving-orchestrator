"""Extract order-preserving falsifiers from the observed cuts, mutate the entry state,
and select interventions on the development panel alone."""

from .recover import *


def delta(a, b):
    return dict(
        n=len(a),
        path=sum(p["path"] != q["path"] for p, q in zip(a, b)),
        positive=sum(diff(p["loss"], q["loss"]) > 0 for p, q in zip(a, b)),
        negative=sum(diff(p["loss"], q["loss"]) < 0 for p, q in zip(a, b)),
    )


def offsets(programs, Y):
    # Test representational changes that move observed rewards across thresholds
    # used by comparisons. All pair orders and ties must be preserved.
    cuts = set()
    for program in programs:
        for s in program:
            for v in ast.walk(unpack(s)):
                if isinstance(v, ast.Compare):
                    cuts.update(
                        n.value
                        for n in ast.walk(v)
                        if isinstance(n, ast.Constant) and type(n.value) == int
                    )
    grid = sorted(set(Y))
    moves = sorted(
        {
            z
            for v in cuts
            for z in (v - max(grid) - 1, v - min(grid) + 1)
            if max(abs(min(grid) + z), abs(max(grid) + z)) < CAP
        }
    )
    for z in moves:
        if not all(x + z < y + z for x, y in zip(grid, grid[1:])):
            raise ValueError("order changed")
    return sorted({moves[0], moves[-1]})


def entries(p):
    # Replace conditional initialization with each branch in turn.
    yield tuple(p)
    for slot, s in enumerate(p):
        tree = unpack(s)
        if isinstance(tree, ast.IfExp):
            for arm in [tree.body, tree.orelse]:
                q = list(p)
                q[slot] = f"({s}) if t else ({ast.unparse(arm)})"
                yield tuple(q)


def calibrate(cache):
    data = read(ROOT29 / "recovered.json")
    batch = Batch(fitrows(cache))
    refs = references([r[:-1] for r in batch.rows])

    def order(v):
        return (
            -v["worst"],
            -v["quality"],
            sum(map(len, v["program"])),
            str(v["program"]),
        )

    seen = {}
    for v in sorted(data["all"], key=order):
        seen.setdefault(v["trajectory"], v)
    parents = [v["program"] for v in list(seen.values())[:6]]
    pre = batch.play(parents[0])
    moves = offsets(parents, [q for row in pre for q in row["prefix"]])
    trials = []
    for p in sorted({p for v in parents for p in entries(v)}):
        first = batch.play(p)
        contrasts = [delta(first, batch.play(p, offset=z)) for z in moves]
        score = mark(batch, first, refs)
        trials.append(
            dict(
                program=p,
                **score,
                shift=contrasts,
                stable=all(c["path"] == 0 for c in contrasts),
            )
        )
    good = sorted([v for v in trials if v["stable"]], key=order)
    if not good:
        raise ValueError("failed invariance")
    policy = good[0]["program"]
    clean = batch.play(policy, record=True)
    resets = {}
    for mode in [
        "wipe",
        "drop_a",
        "drop_b",
        "hide_x",
        "hide_y",
        "shuffle_y",
        "stateless",
    ]:
        resets[mode] = delta(clean, batch.play(policy, mode=mode))
    print("best", policy, good[0]["summary"], resets, flush=True)
    probes = read(ROOT29 / "replies.json")
    effects = {}
    for k, r in probes.items():
        if not k.startswith("p"):
            continue
        try:
            masks = [interpret(decode(r["text"], "probe"), z["prefix"]) for z in clean]
            if not all(
                type(row) == list and all(type(i) == int and 0 <= i < 13 for i in row)
                for row in masks
            ):
                raise ValueError("bad index")
        except Exception as err:
            effects[k] = dict(error=type(err).__name__)
            continue
        effects[k] = dict(
            delta(clean, batch.play(policy, mask=masks)),
            skips=sum(not m for m in masks),
            cost=sum(map(len, masks)),
        )
    # Generate single-packet counterfactuals, then reduce the suite by real
    # witness coverage, keeping both reversible gains and losses.
    cases = {}
    ablations = {}
    for j in range(13):
        alt = batch.play(policy, mask=[[j]] * len(clean))
        ablations[j] = delta(clean, alt)
        cases[j] = {
            (i, diff(v["loss"], w["loss"]))
            for i, (v, w) in enumerate(zip(clean, alt))
            if diff(v["loss"], w["loss"])
        }
    allcases = set.union(*cases.values())
    minimal = next(
        seq
        for count in range(14)
        for seq in combinations(range(13), count)
        if set().union(*(cases[k] for k in seq)) == allcases
    )
    print("diagnostics", moves, len(trials), len(good), minimal, effects, flush=True)
    put(
        ROOT29 / "choice.json",
        dict(
            selected=policy,
            previous=parents[0],
            changes=moves,
            tests=trials,
            accepted=len(good),
            erase=resets,
            ablation=ablations,
            probes=effects,
            cover=sorted(minimal),
            examples=len(allcases),
        ),
    )


if __name__ == "__main__":
    calibrate(Path(sys.argv[1]))
