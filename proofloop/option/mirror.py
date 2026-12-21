"""Expand the training support after an almost one-sided choice. No fresh labels."""

from .learn import *


def expand(group, off):
    out = []
    keys = (
        ("field0", "field4", "field10", "own")
        if off
        else ("field0", "field4", "field10", "own", "both", "knn")
    )
    for item in group.values():
        for row in item["rows"]:
            for i, a in enumerate(keys):
                for j, b in enumerate(keys):
                    if i == j:
                        continue
                    u, x = row[2][a]
                    v, y = row[2][b]
                    out.append(Task(a, b, 1, 1, 6, x, y, u, v))
    return out


def adapt(cache, folder=None):
    # Archive the labels of identical tables separately for the tool withdrawal arm.
    original = read(HOME / "trained.json")
    book = {} if folder else read(HOME / "mirror_model.json")
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    old = [archival(cache, n) for n in DEV]
    output = {}
    for off in (False, True):
        stages = []
        seed = original[str(off)]["stages"][-1]["exam"]
        observed = [expand(g[off], off) for g in old]
        # Fixed subsample by input index, retaining both arm orders.
        train = sum(
            [
                [t for i, t in enumerate(g) if (i // (12 if off else 30)) % 6 == 0]
                for g in observed[:3]
            ],
            [],
        )
        board = lattice(train)
        val = [g for g in observed[3:]]
        choices = {}
        explorers = [0, 1, 2, 3, 4, 5, 6, 11, 12]

        def candidate(a):
            if a in choices:
                return choices[a]
            p, y = build(board, a)
            if sum(value(t, *run(t, p)[:2]) for t in train) != y:
                raise AssertionError("lattice")
            ranking = [evaluate(p, g) for g in val]
            choices[a] = dict(axes=a, score=ranking)
            return choices[a]

        def grade(r):
            nums = r["score"]
            return (
                min(v["gain"] for v in nums),
                sum(v["gain"] for v in nums),
                -sum(v["reviews"] for v in nums),
                -len(r["axes"]),
            )

        def leader(pool):
            return max(map(candidate, sorted(pool)), key=grade)

        def grow(pool):
            best = set(leader(pool)["axes"])
            return {
                tuple(sorted(best ^ {i})) for i in explorers if len(best ^ {i}) <= 4
            }

        plain = {()}
        pool = {()}
        text = "Observed prior actions " + str(seed["actions"]) + "."
        for i in range(3):
            prompt = (
                "The initial training uses fixed roles. Now both orders for each solver pair are tested. Each policy can commit its remaining calls to 0 left or 1 right, or buy 2 one left or 3 one right call and reconsider. Suggest anonymous history fields for learning this policy. "
                + text
                + " Available ids "
                + str([(j, LABELS[j]) for j in explorers])
                + ". Return only JSON, 3 lists of up to 4 field id integers within one outer list. Propose different interactions."
            )
            src = request(
                folder,
                book,
                ("withdraw" if off else "mixed") + str(i),
                prompt,
                261811 + 100 * int(off) + i,
                116,
                0.35 + 0.1 * i,
            )
            proposed = [
                a for a in proposals(src) if len(a) <= 4 and set(a) <= set(explorers)
            ]
            pool.update(grow(pool))
            pool.update(proposed)
            plain.update(grow(plain))
            top = leader(pool)
            p, _ = build(board, top["axes"])
            witness = diagnose(val[i % 2][::7], p)
            text = (
                "Best set "
                + str(top["axes"])
                + ". Errors [chosen,better,total lost,count] "
                + str(witness["mistakes"])
                + "."
            )
            stages.append(
                dict(
                    winner=top,
                    without=leader(plain),
                    offer=proposed,
                    errors=witness,
                    checked=len(pool),
                )
            )
            print(off, i, len(pool), text, grade(top), flush=True)
        output[str(off)] = dict(
            rounds=stages,
            policies={
                name: build(board, item["axes"])[0]
                for name, item in (("balanced", top), ("independent", leader(plain)))
            },
            tasks=len(train),
        )
    put(HOME / "mirror_model.json", book)
    put(HOME / "mirror.json", output)


if __name__ == "__main__":
    adapt(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
