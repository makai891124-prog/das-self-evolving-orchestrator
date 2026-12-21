"""Repeated behaviour prompts independent rewrites. Learn tests on actual frontiers."""

from .search import *
from ..summit.program import run as machine
from itertools import combinations
from horizon10.options import covers


def exams():
    probes = []
    for item in read(MATH / "options.json")["334"]["examples"].values():
        A, B = item["old"], item["after"]
        bag = A + B
        # Include both intervention directions, duplicates, and unchanged rewards
        # with one coordinate reduced. Label by actual feasible targets.
        groups = [
            A,
            B,
            A[::-1],
            bag,
            [[x - 1, y] for x, y in A],
            [[x, y - 1] for x, y in B],
        ]
        for L, R in product(groups, repeat=2):
            if (L, R) not in probes:
                probes.append((L, R))
    return probes


def test_sensor(src, pairs):
    count = 0
    error = None
    false_positive = 0
    false_negative = 0
    first = None
    for A, B in pairs:
        truth = any(not covers(A, p) for p in B)
        try:
            ok = machine(sensor(src), A, B)
            if type(ok) not in (bool, int):
                raise ValueError("scalar")
            if bool(ok) != truth:
                if first is None:
                    first = [A, B, truth, ok]
                if truth:
                    false_negative += 1
                else:
                    false_positive += 1
            else:
                count += 1
        except Exception as e:
            error = type(e).__name__ + " " + str(e)[:60]
            break
    return dict(
        n=len(pairs),
        correct=count,
        fp=false_positive,
        fn=false_negative,
        exception=error,
        example=first,
    )


@lru_cache(None)
def sensor(src):
    return parse(src, "novel")


def trigger(results):
    good = [v["hash"] for v in results.values() if not v["errors"]]
    return dict(
        total=len(results),
        valid=len(good),
        distinct=len(set(good)),
        largest_family=max(Counter(good).values()),
        best=max([v["quality"] for v in results.values() if not v["errors"]]),
    )


def restart(cache, folder):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(HOME28 / "restart.json")
    old = read(HOME28 / "learning.json")
    H = old["history"].copy()
    former = read(HOME28 / "responses.json")
    notes = trigger(H)
    tests = exams()
    records = {}
    evidence = {}
    chosen = old["selected"]
    tr = notes["valid"] > notes["distinct"]
    if not tr:
        raise ValueError("trigger missing")
    rows = list(training(cache))
    controls = [
        [solve(k, t, False, o, d)[0] for k in ("near", "chosen")]
        for _, o, _, t, d in rows
    ]
    diagrams = []
    seen = {v["hash"] for v in H.values() if not v["errors"]}
    for t in range(4):
        prompt = """Write def novel(A,B): given two nonempty lists of possible score vectors (lists of integers), return True if replacing menu A by B makes some previously impossible simultaneous minimum requirements achievable. Each vector records one plan's payoffs across possible worlds. Larger is better for every coordinate. Exactly one plan must be used. Handle arbitrary dimensions. Invent your own mathematical test. Only output the short function."""
        if records:
            pick = max(records, key=lambda k: records[k]["correct"])
            if records[pick]["correct"] == len(tests):
                prompt += " Propose an independent implementation."
            else:
                prompt += (
                    " Previous candidate: "
                    + book[pick]["text"]
                    + " Feedback [A,B,expected,returned] or error: "
                    + str(records[pick]["example"] or records[pick]["exception"])
                )
        k = "sensor" + str(t)
        src = request(folder, book, k, prompt, 28980 + t, 285, 0.23 + 0.11 * t)
        records[k] = test_sensor(src, tests)
        print(k, records[k], flush=True)
        for r in range(2):
            key = "rewrite" + str(t) + str(r)
            prompt = """Invent a sequential optimizer def step(X,Y,M): and return [p,m]. X has the 14 to 17 points observed so far, each a list of d integer coordinates from -1000 to 1000. Y contains their loss ranks, Y[i]==0 means best. M starts as []. Return p as your next d integers and m as a flat list of up to 80 integer memory values of your design. Each new measurement enters X,Y before your next call. Four calls in all. Maximize improvement on continuous, bit (sign projection) and tabular (nearest available point) tasks. Design your own new primitive operator using Y. Invent an evolving feature of the observations that changes the next query. No externally supplied rules. Use // integer division. No exponentiation, imports, nested functions, floats or randomness. Return only a compact function. """
            prompt += (
                "Earlier programs kept producing identical actions. Summary: "
                + str(notes)
                + ". Recent candidates, including how many of the 424 queries change after perturbing ranks or erasing state: "
                + str(list(evidence.items())[-4:])
            )
            if r:
                prompt += " Find a different mechanism. Simplicity is important."
            if diagrams and diagrams[-1]["changed"] and r == 0:
                prompt += (
                    " Reconsider this improved program based on its failures: "
                    + book[diagrams[-1]["best"]]["text"]
                )
            src = request(
                folder, book, key, prompt, 28600 + 10 * t + r, 395, 0.33 + 0.35 * r
            )
            v = assess(rows, controls, src)
            H[key] = v
            note = dict(
                error=dict(v["errors"]),
                wins=v["net_vs_near_then_v27"],
                repeat=v["hash"] in seen,
            )
            if not v["errors"]:
                seen.add(v["hash"])
                changes = Counter()
                for _, _, _, task, d in rows:
                    paid, _ = start(task, d, False)
                    m = []
                    for _ in range(4):
                        x, n = apply(src, paid, m)
                        for tag, F, M in [
                            ("rank", [(-y, q) for y, q in paid], m),
                            ("memory", paid, []),
                        ]:
                            try:
                                q, _ = apply(src, F, M)
                                changes[tag] += int(q != x)
                            except Exception:
                                changes["ablation_error"] += 1
                        paid.append(task.buy(x))
                        m = n
                note.update(changes)
            evidence[key] = note
            print(key, v["quality"], note, flush=True)
        pool = [k for k in H if not H[k]["errors"]]
        best = max(
            pool,
            key=lambda k: (
                H[k]["quality"],
                H[k]["worst"],
                -len((book if k in book else former)[k]["text"]),
            ),
        )
        diagrams.append(dict(best=best, changed=best != chosen))
        chosen = best
    put(HOME28 / "restart.json", book)
    put(
        HOME28 / "operators.json",
        dict(
            initial=notes,
            trajectory=diagrams,
            final=trigger(H),
            history=H,
            tests=records,
            selected=chosen,
            metric=max(records, key=lambda k: records[k]["correct"]),
            evidence=evidence,
        ),
    )


if __name__ == "__main__":
    restart(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
