"""Development-only diagnosis of pair discrimination. Run with the folder containing old grid shards.

No new evaluations. The dictionary was generated adaptively on A. Group reselection
and null randomization hold it fixed and cannot remove this source of selection.
B uses the same contrast on spent histories, with a different prefix controller.
Neither panel is a new blind test. A pairwise ordering is not a deployable decision.
"""

import json
import sys
from pathlib import Path
from collections import Counter, defaultdict
import numpy as np

from .observe43.evolve import HERE, arrays, cases, conflicts, encode, observe, read


FIRST = "add(center(sub(X,low(rank(X)))),first(X))"


def count(d):
    return [int((d == k).sum()) for k in (1, -1, 0)]


def comparable(rows, version, mirror, bare):
    # Match A's contrast exactly even on B, rather than comparing to the best of three alternatives.
    groups = defaultdict(lambda: defaultdict(list))
    for k, r in enumerate(rows):
        v, t, b, i, j, o, m, a = r["idx"]
        p = r["p"]
        if (v, m, a) != (version, mirror, bare) or p not in (1, 3):
            continue
        g = groups[t, b, i, o, p, r["progress"]]
        g[r["diagonal"][4 - p]].append(k)
    return [(g[1][0], g[-1][0]) for g in groups.values() if 1 in g and -1 in g]


def assess(rows, pairs, voters):
    if not pairs:
        return dict(
            pairs=0,
            groups=0,
            first=None,
            voters=None,
            reason="No matched contrast with initial law 1 or 3",
        )
    # All coordinates are in [-5,5]. low(rank(X)) vanishes in each column,
    # center has zero column mean, and the broadcast first row survives the final mean.
    programs = list(dict.fromkeys([FIRST] + [s for s, sign in voters]))
    sample = [arrays(rows[k]["raw"]) for pair in pairs for k in pair]

    def directions(fn):
        vals = np.array([encode(fn(x, y)) for x, y in sample], dtype=np.int64)
        assert vals.min() > -4000000
        return np.sign(vals[::2] - vals[1::2])

    d = directions(lambda x, y: observe(programs, x, y))

    def vote(mat):
        return np.sign(sum(sgn * mat[:, programs.index(s)] for s, sgn in voters))

    direct = directions(lambda x, y: [round(float(u), 6) for u in x[:12].mean(axis=1)])
    assert np.array_equal(d[:, 0], direct[:, 0])
    binary = np.array([rows[i]["idx"][1] != "bbob" for i, j in pairs])
    # A representation-only stress, never claimed as fresh physical policy rollouts.
    flip = directions(lambda x, y: observe([FIRST], -x, y))[:, 0]
    assert np.array_equal(flip, -d[:, 0])
    return dict(
        pairs=len(pairs),
        groups=len({tuple(rows[i]["idx"][:4]) for i, j in pairs}),
        first=count(d[:, 0]),
        voters=count(vote(d)),
        first_binary=count(d[binary, 0]),
        reflected_first_binary=count(flip[binary]),
        pilot_rows=[count(u) for u in direct.T],
    )


def examine(folder):
    genes = read(HERE / "genes.json")
    rows = list(cases(folder))
    source = conflicts(rows)
    assert set(source) == set(comparable(rows, 0, 0, 0))
    epochs = genes["rounds"]
    voters = epochs[-1]["elected"]
    assert sum(r["elected"][0] == [FIRST, 1] for r in epochs) == 3
    mismatch = Counter()
    for r in rows:
        x, y = arrays(r["raw"])
        assert np.abs(x).max() <= 5
        exact, simple = observe([FIRST, "first(X)"], x, y)
        mismatch["rounded"] += int(exact != simple)
        mismatch["encoded"] += int(encode([exact]) != encode([simple]))
        if exact != simple:
            mismatch[f"rounded_{r['idx'][1]}_{x.shape[1]}"] += 1
    names = list(genes["genes"])
    D = np.array([genes["genes"][s]["direction"] for s in names], dtype=np.int64)
    groups = defaultdict(list)
    for k, (i, j) in enumerate(source):
        h = tuple(rows[i]["idx"][:4])
        assert h == tuple(rows[j]["idx"][:4])
        groups[h].append(k)
    compressed = np.stack([D[:, ids].sum(axis=1) for ids in groups.values()], axis=1)
    totals = D.sum(axis=1)
    sizes = np.array(list(map(len, names)))

    def election(train):
        # Reproduce the residual-weighted election in evolve.py, including
        # elimination of signed duplicates on the *training* columns only.
        A = D[:, train]
        margin = np.zeros(len(train), dtype=int)
        taken = np.zeros(len(names), dtype=bool)
        vote = []
        for _ in range(28):
            gain = A @ (1 + 3 * (margin <= 0) + (margin < 0))
            val = 100 * np.abs(gain) - sizes
            val[taken] = -10000
            k = int(val.argmax())
            if val[k] < -300:
                break
            sg = 1 if gain[k] >= 0 else -1
            vote.append((k, sg))
            margin += A[k] * sg
            taken |= (A == A[k]).all(axis=1) | (A == -A[k]).all(axis=1)
        return vote

    full = election(np.arange(len(source)))
    assert [[names[k], s] for k, s in full] == voters
    j = full[0][0]
    assert names[j] == FIRST and totals[j] > 0
    hold = np.zeros(len(source), dtype=int)
    held_vote = np.zeros_like(hold)
    selected = Counter()
    for ids in groups.values():
        vote = election(np.delete(np.arange(len(source)), ids))
        k, sign = vote[0]
        held_vote[ids] = np.sign(sum(s * D[u, ids] for u, s in vote))
        selected[("+" if sign > 0 else "-") + names[k]] += 1
        hold[ids] = sign * D[k, ids]
    # Jointly swap the two labels in every pair of a given history group.
    # Compare the same signed size-penalized maximum across the entire fixed pool.
    trials = 8192
    rng = np.random.default_rng(43017)
    swaps = rng.choice([-1, 1], size=(trials, len(groups)))
    scores = np.abs(swaps @ compressed.T)
    # At zero initial margin the original election weights every pair by four.
    best = (scores * 400 - sizes).max(axis=1)
    first = int((scores[:, j] >= totals[j]).sum())
    any_feature = int((best >= 400 * totals[j] - sizes[j]).sum())
    tables = {
        str(m) + str(a): assess(rows, comparable(rows, 1, m, a), voters)
        for m in range(2)
        for a in range(2)
    }
    original = assess(rows, source, voters)
    assert (
        original["first"] == count(D[j])
        and original["voters"][0] == epochs[-1]["majority"]
    )
    return dict(
        note=__doc__,
        counts="ordered, reversed, tied. B keys are mirror bit then bare bit.",
        champion=FIRST,
        reduced="first(X) with the implicit scalar mean",
        rows=len(rows),
        mismatches=dict(mismatch),
        A=original,
        B=tables,
        dictionary=dict(
            programs=len(names),
            directions=len(set(map(tuple, D))),
            up_to_sign=len({min(tuple(v), tuple(-v)) for v in D}),
        ),
        reselect=dict(
            signed_winners=selected, outcomes=count(hold), voters=count(held_vote)
        ),
        conditional_label_swaps=dict(
            seed=43017,
            trials=trials,
            match_fixed_first=first,
            match_reselected_penalized_score=any_feature,
        ),
    )


if __name__ == "__main__":
    result = examine(Path(sys.argv[1]))
    path = Path(__file__).with_suffix(".json")
    if not path.exists():
        path.write_text(json.dumps(result, indent=1) + "\n", encoding="utf8")
    assert result == read(path)
    print(
        result["dictionary"],
        result["reselect"]["outcomes"],
        result["conditional_label_swaps"],
    )
    for name, v in {"A": result["A"], **result["B"]}.items():
        print(name, v["pairs"], v["first"], v["voters"])
