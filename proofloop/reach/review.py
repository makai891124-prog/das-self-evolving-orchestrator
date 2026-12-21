"""Counterexample-guided discovery of a one-channel decision program.

The generic interpreter may return sets of actions. Use a model to infer
when an audit channel can be settled from those sets. Exhaustively reject
invalid declarations before importing a rule into the monitor.
"""

from .discover import *
from itertools import combinations


def sets():
    return [list(c) for k in range(1, 8) for c in combinations(range(7), k)]


def relation_matrix(learned):
    # Factor each channel as a relation between two slots. Derive the second
    # slot from data by finding the projection with no label collisions.
    result = []
    for m in range(3):
        for g in ("reference", "masked"):
            matrix = {}
            for (i, j), bits in zip(PAIRS, learned):
                key = (i, 0 if g == "reference" else j)
                if key in matrix and matrix[key] != bits[m]:
                    break
                matrix[key] = bits[m]
            else:
                result.append((g, matrix))
                break
    return result


def cases(z):
    results = {}
    for source, table in relation_matrix(z):
        for a in sets():
            for b in [[0]] if source == "reference" else sets():
                label = int(all(table[i, j] for i, j in product(a, b)))
                key = (tuple(a), tuple(b))
                if results.setdefault(key, label) != label:
                    raise ValueError("channels not interchangeable")
    return [(list(a), list(b), v) for (a, b), v in results.items()]


def inspect(s, rows):
    f = parse(s, "stable")
    pos = neg = 0
    bad = []
    for a, b, label in rows:
        t = run(f, a, b)
        if type(t) not in (bool, int) or t not in (0, 1):
            raise ValueError("must return bit")
        if int(t) != label:
            bad.append([a, b, label])
            neg += int(t == 1)
        else:
            pos += int(t == 1)
    return [neg, len(bad) - neg, pos, bad[:3]]


def train(data, folder=None):
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
    cache = {} if folder else read(HERE / "review.json")
    study = read(HERE / "lab.json")
    last = study["stages"][-1]["best"][0][-1]
    relation = check_relation(read(HERE / "inferred.json")["relation"])
    all_rows = cases(relation)
    rows = [r for r in all_rows if len(r[0]) == len(r[1]) == 1]
    trials = rows[:]
    pool = {}
    archive = {}
    actors = {}
    failures = {}
    feedback = "Initial labels from the experimental ledger " + str(
        rows[:3] + rows[7:10]
    )
    notes = "High gain vs blank hid a complete tie vs B across four collections. Never optimize by damaging the blank branch."
    stories = [forks(g) for g in data]
    for t in range(3):
        for j in range(3):
            name = "rule" + str(t) + str(j)
            q = (
                "Infer an audit rule from counterexamples. Write def stable(a,b): Inputs are two NONEMPTY sorted lists of possible integer actions 0 through 6, with no repeats. Predict 1 for guaranteed unchanged relative score, 0 if change possible. Labels are [a,b,target]. "
                + feedback
                + " A false positive will be rejected. "
                + [
                    "Use len and integer indexing.",
                    "Try to falsify your rule for ambiguous collections.",
                    "Keep it short, consider uncertainty on either side.",
                ][j]
                + " Python only. No explanation."
            )
            s = request(
                folder, cache, name, q, 218310 + 3 * t + j, 122, 0.13 + 0.22 * j
            )
            try:
                res = inspect(s, trials)
                pool[name] = s
            except Exception as ex:
                failures[name] = type(ex).__name__
            if folder:
                print(
                    name,
                    failures.get(name, res[:3] if name in pool else None),
                    flush=True,
                )
        results = {k: inspect(s, trials) for k, s in pool.items()}
        selected = min(results, key=lambda k: results[k][:2]) if results else None
        counter = []
        if selected:
            # Find minimal unseen disagreements before asking for the next program.
            ordered = sorted(all_rows, key=lambda r: len(r[0]) + len(r[1]))
            for n in (0, 1):
                ref = [r for r in ordered if r[2] == n]
                diag = inspect(pool[selected], ref)
                counter += diag[-1]
            if counter:
                trials += counter
                feedback = (
                    "Last function "
                    + pool[selected].replace(chr(96), "")[:210]
                    + " failed on "
                    + str(counter)[:260]
                    + ". Positive cases "
                    + str(rows[::8][:4])
                    + ". Correct its logic."
                )
            else:
                feedback = (
                    "Earlier rule fits so far. Independently infer another simple rule from "
                    + str(
                        rows[::8][:3]
                        + rows[1:3]
                        + [r for r in all_rows if len(r[0]) + len(r[1]) > 2][:3]
                    )
                    + "."
                )
        for j in range(2):
            name = "change" + str(t) + str(j)
            q = (
                "Write def use(x,y,a,b,t,d,k): single integers x and y paid improvements for A,B, a,b counts, t positive elapsed blocks, d domain changes, k=0. Return one integer 0 to 6 calls for A (B gets remaining), or -1 to permanently use B. "
                + notes
                + " Seek actual useful activity, no extra budget, distinguish inactivity from permanent retirement. "
                + [
                    "Use actual progress and small call counts.",
                    "Propose a short experiment and a conditional exit.",
                ][j]
                + " Integer comparisons only, at most three ifs, no commentary."
            )
            s = request(
                folder, cache, name, q, 216101 + 2 * t + j, 155, 0.32 + j * 0.28
            )
            try:
                r = measure(s, stories)
                actors[name] = r
            except Exception as ex:
                failures[name] = type(ex).__name__
        rank = []
        for k, r in actors.items():
            if sum(v[3] for v in r) and sum(v[4] for v in r):
                rank.append(
                    (
                        min(v[0] for v in r),
                        sum(v[0] for v in r),
                        sum(v[2] for v in r),
                        k,
                    )
                )
        rank.sort(reverse=True)
        if rank:
            chosen = rank[0][-1]
            notes = (
                "Previous results vs B "
                + str([v[0] for v in actors[chosen]])
                + " and vs zero input "
                + str([v[2] for v in actors[chosen]])
                + ". Improve the worst actual loss."
            )
        else:
            notes = "None showed actual nontrivial actions sensitive to feedback. Test a different branch."
        archive[t] = dict(
            screen=results, selected=selected, refutations=counter, activity=rank
        )
        if folder:
            print("round", t, selected, counter, rank[:1], flush=True)
    verified = {}
    tested = {}
    for k, s in pool.items():
        if s not in tested:
            tested[s] = inspect(s, all_rows)
        verified[k] = tested[s]
    valid = [k for k, r in verified.items() if r[:2] == [0, 0]]
    if folder:
        put(folder / "review.json", cache)
    best = rank[0][-1] if rank else last
    return dict(
        stages=archive,
        invalid=failures,
        cases=len(all_rows),
        checked=verified,
        passed=valid,
        selected=min(valid, key=lambda k: len(pool[k])) if valid else None,
        challenger=best,
        measurements=actors,
        first=last,
    )


if __name__ == "__main__":
    folder = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    z = train(history(Path(sys.argv[1])), folder)
    put((folder or HERE) / "validated.json", z)
    print(z["selected"], z["challenger"], z["cases"])
