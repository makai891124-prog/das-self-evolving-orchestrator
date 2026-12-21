"""Mine effect relations from executable interventions. Check zero responses on a spanning family."""

from .lab import *
from .abstract import envelope, states
from itertools import product
from dataclasses import asdict, replace

LABELS = ("net", "information", "work")
ACTIONS = range(7)
PAIRS = list(product(ACTIONS, repeat=2))


def delta(main, control, blank):
    return (
        control.loss - main.loss,
        blank.loss - main.loss,
        main.cycles - control.cycles,
    )


def effect(block, i, j):
    return delta(block[i], block[0], block[j])


def generators():
    # Linear, additive ledger. Allow even counterfactual outcome assignments
    # that cannot occur on the finite archive. This enlarges the proof domain.
    zero = e.Event(*([0] * 8))
    for field in ("loss", "cycles"):
        for i in ACTIONS:
            row = [zero] * 7
            row[i] = replace(zero, **{field: 1})
            yield row


def exposed(block):
    return {(i, j, m) for i, j in PAIRS for m, v in enumerate(effect(block, i, j)) if v}


def propose(data, study):
    removed = set()
    rounds = []
    sources = []
    witnesses = {}

    def update(table, probes, source):
        n = len(removed)
        for i, j in probes:
            for m, x in enumerate(effect(table, i, j)):
                if x and (i, j, m) not in removed:
                    removed.add((i, j, m))
                    witnesses[str((i, j, m))] = [source, x]
        return len(removed) - n

    for t, g in enumerate(data):
        stories = forks(g)
        ordered = study["experiments"].get("probe" + str(t), [])
        n = len(removed)
        for b, i, j in ordered:
            for r in range(0, len(stories), len(g)):
                update(stories[r][b][1], [(i, j)], ["model", t, r, b])
        rounds.append([t, len(ordered), len(removed) - n, len(removed)])
        for r in range(0, len(stories), len(g)):
            sources.extend(
                (["archive", t, r, z], block) for z, (_, block) in enumerate(stories[r])
            )
    # Ask for a real block that breaks the largest number of surviving hypotheses.
    # Finish with independent formal inputs, so "no hit" cannot certify a claim.
    for pool in (sources, [(["basis", i], z) for i, z in enumerate(generators())]):
        broken = [exposed(block) for _, block in pool]
        while pool:
            idx = max(range(len(pool)), key=lambda i: len(broken[i] - removed))
            name, block = pool[idx]
            gain = update(block, PAIRS, name)
            if not gain:
                break
            rounds.append([name, 49, gain, len(removed)])
    relation = [[int((i, j, m) not in removed) for m in range(3)] for i, j in PAIRS]
    return dict(rounds=rounds, witnesses=witnesses, relation=relation)


def check_relation(relation):
    truth = [
        [int(all(effect(row, i, j)[m] == 0 for row in generators())) for m in range(3)]
        for i, j in PAIRS
    ]
    if relation != truth:
        raise ValueError("nonzero coefficient or missing invariant")
    return tuple(tuple(row) for row in relation)


@lru_cache(4096)
def certify(mask, relation):
    result = [True] * len(LABELS)
    for left, right in mask:
        for i, j in product(left, right):
            for m, flag in enumerate(relation[i * 7 + j]):
                if not flag:
                    result[m] = False
    return tuple(result)


def probes(data, study, job, withdraw, cap):
    # Only the training bank for this solver pair and resource mode.
    rows = []
    for t, g in enumerate(data):
        grid = e.bank(g, job, withdraw, cap)
        stream = next(e.routes(grid))
        for h, i, j in study["experiments"].get("probe" + str(t), []):
            rows.append(([t, h], stream[h][1]))
    # Complete the witness pool by active distinction of remaining pairs.
    seen = set()
    for _, block in rows:
        seen.update(exposed(block))
    extra = []
    for t, g in enumerate(data):
        for h, (_, block) in enumerate(next(e.routes(e.bank(g, job, withdraw, cap)))):
            if not (exposed(block) - seen):
                continue
            extra.append(([t, h], block))
            seen.update(exposed(block))
    return rows + extra


def witnesses(probe_rows):
    return [
        [
            next(
                (
                    [addr, effect(block, i, j)[m]]
                    for addr, block in probe_rows
                    if effect(block, i, j)[m]
                ),
                None,
            )
            for m in range(3)
        ]
        for i, j in PAIRS
    ]


def evolve(data):
    study = read(HERE / "lab.json")
    result = propose(data, study)
    check_relation(result["relation"])
    result["splices"] = {
        str((job, wd, cap)): witnesses(probes(data, study, job, wd, cap))
        for job, wd, cap in product((14, 23), (False, True), (False, True))
    }
    return result


def point(source, k, a, b, v, t, d):
    # No knowledge of the incoming table, actions, costs or outcomes.
    i = 0 if a else max(0, e.decide(source, *v, t, d, k))
    j = 0 if b else max(0, e.decide(source, 0, 0, 0, 0, t, d, k))
    return i, j


def audit(route, source, k, relation, pool, model, detail=False):
    observations = list(states(route, source, k))
    changes = [delta(r[-3], r[-2], r[-1]) for r in observations]
    n = len(route)
    first = [None] * 3
    joint = legacy = None
    possible = [0] * 3
    quiet = [0] * 3
    missed = [0] * 3
    losses = [0] * 3
    witness = [None] * 3
    steps = []
    suffix = [[-1] * 3 for _ in range(n + 1)]
    for i in reversed(range(n)):
        suffix[i] = [i if changes[i][m] else suffix[i + 1][m] for m in range(3)]
    for i, row in enumerate(observations[:-1]):
        _, _, a, b, v, t, d, *_ = row
        if a and b and legacy is None:
            legacy = t
        if joint is not None and not detail:
            continue
        mask = envelope(source, k, row)
        closed = model(mask)
        if closed != certify(mask, relation):
            raise ValueError("response rule contradicted")
        u, j = point(source, k, a, b, v, t, d)
        if u not in mask[0][0] or j not in mask[0][1]:
            raise ValueError("bad first abstraction")
        proof = pool[7 * u + j]
        for m, f in enumerate(closed):
            if f:
                if suffix[t][m] >= 0 or proof[m]:
                    raise ValueError("certificate refuted")
                if first[m] is None:
                    first[m] = t
            elif proof[m]:
                possible[m] += 1
                if witness[m] is None:
                    witness[m] = [t, u, j, *proof[m]]
            elif not changes[i][m]:
                missed[m] += 1
            if not f and not changes[i][m]:
                quiet[m] += 1
                losses[m] += int(suffix[t][m] >= 0)
        if all(closed) and joint is None:
            joint = t
        if detail:
            steps.append(
                dict(
                    t=t,
                    actions=[u, j],
                    closed=closed,
                    possible=proof,
                    actual=changes[i],
                    envelope=mask,
                )
            )
    main = [r[-3] for r in observations]
    r = dict(
        joint=joint,
        partial=first,
        legacy=legacy,
        possible=possible,
        quiet=quiet,
        undetermined_quiet=missed,
        subsequent_movement=losses,
        first_witness=witness,
        totals=[sum(col) for col in zip(*changes)],
        loss=sum(x.loss for x in main),
        tools=sum(x.tools for x in main),
        calls=sum(x.calls for x in main),
        cycles=sum(x.cycles for x in main),
    )
    if detail:
        r["steps"] = steps
    return r


if __name__ == "__main__":
    z = evolve(history(Path(sys.argv[1])))
    print(z["rounds"])
    put(HERE / "inferred.json", z)
