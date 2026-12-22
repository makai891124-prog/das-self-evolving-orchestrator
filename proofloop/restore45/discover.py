"""Exhaustive intervention language and shortest counterexamples. No task names are available to policies."""

from .world import *
import ast
from copy import deepcopy

SCHEDULES = list(itertools.product(range(4), repeat=5))


def closure(sequence):
    x = 0
    z = []
    for m in sequence:
        x |= m
        z.append(x)
    return tuple(z)


def bits(s):
    return sum(int(m).bit_count() for m in s)


def code(s):
    return sum(int(m) * 4 ** (4 - i) for i, m in enumerate(s))


def flipped(a, b):
    return bits([i ^ j for i, j in zip(a, b)])


def counts(values):
    values = list(values)
    return [sum(int(z == k) for z in values) for k in (1, -1, 0)]


def expanded(row):
    def traverse(j):
        if j < 0:
            return [row["val"][-1 - j]]
        return [z for k in row["nodes"][j][2] for z in traverse(k)]

    return traverse(0)


def old_graph(folder=None):
    rows = []
    ptr = 0
    if folder is None:
        rows = read(HERE / "training.json")
    for record in read(HERE / "meter.json"):
        t = record["t"]
        k = record["b"]
        if folder is not None:
            with gzip.open(folder / f"{t}{k}.gz", "rt", encoding="utf8") as fp:
                rows.extend(json.load(fp))
        values = rows[ptr : ptr + record["n"]]
        assert digest(values) == record["sha"]
        ptr += len(values)
    assert ptr == len(rows) == 1202
    return rows


def matrix(rows):
    return np.array([expanded(r) for r in rows], dtype=np.int8)


def circuit(rows, values):
    # Let the system infer the minimum logical edit to disprove a sufficiency claim.
    constant = [i for i, s in enumerate(SCHEDULES) if len(set(s)) == 1]
    monotone = [i for i, s in enumerate(SCHEDULES) if s == closure(s)]
    families = {
        "fixed": constant,
        "no_restore": monotone,
        "rank_only": [i for i, s in enumerate(SCHEDULES) if all(m < 2 for m in s)],
        "proposal_only": [
            i for i, s in enumerate(SCHEDULES) if all(m in (0, 2) for m in s)
        ],
        "one_switch": [
            i
            for i, s in enumerate(SCHEDULES)
            if sum(x != y for x, y in zip(s, s[1:])) <= 1
        ],
        "all": list(range(1024)),
    }
    order = sorted(range(1024), key=lambda j: (bits(SCHEDULES[j]), j))
    table = {}
    for name, choices in families.items():
        best = values[:, choices].max(axis=1)
        j = max(
            choices, key=lambda j: (int(values[:, j].sum()), -bits(SCHEDULES[j]), -j)
        )
        defeated = np.flatnonzero(values.max(axis=1) > best)
        table[name] = dict(
            size=len(choices),
            upper=int(sum(best > 0)),
            global_choice=SCHEDULES[j],
            global_record=counts(values[:, j]),
            violations=len(defeated),
            example=next(
                (
                    [rows[i]["idx"], SCHEDULES[k]]
                    for i in defeated[:1]
                    for k in order
                    if values[i, k] > 0
                ),
                None,
            ),
        )
    cert = []
    for r, y in zip(rows, values):
        if max(y) <= 0:
            continue
        j = next(i for i in order if y[i] > 0)
        s = SCHEDULES[j]
        cert.append(
            dict(
                idx=r["idx"],
                mask=s,
                edits=bits(s),
                permanent=int(y[code(closure(s))]),
                need_return=not any(y[i] > 0 for i in monotone),
            )
        )

    def effects(indices):
        return [counts(values[indices, i]) for i in (0, 341, 682, 1023)]

    data = read(SRC / "reopen44/programs.json")["programs"]
    rescue = []
    needs = []
    for j, r in enumerate(rows):
        t, k, i, a, h = r["idx"]
        if k[-1] == "1" or h:
            continue
        x = old_row(t, k, i, a)
        wins = [o for o in range(1, 5) if x["reachable"][o] > 0 and x["effect"][o] > 0]
        if not wins:
            continue
        rescue.append(j)
        if all(
            any(
                q < 0 and not v
                for q, v in zip(x["rank"], b.project(x["rank"], data[o - 1]["prog"]))
            )
            for o in wins
        ):
            needs.append(j)

    def group(z):
        return dict(
            n=len(z),
            any=int(sum(values[z].max(axis=1) > 0)),
            monotone=int(sum(values[z][:, monotone].max(axis=1) > 0)),
            effects=effects(z),
        )

    return dict(
        families=table,
        proof=cert,
        old=group(rescue),
        hard=group(needs),
        global_fixed=effects(slice(None)),
    )


@lru_cache(None)
def old_table(t, batch):
    return read(b.HERE / f"{t}{batch}.json")


def old_row(t, k, i, a):
    return old_table(t, k[0])[k][4 * i + a]["main"]


def edits(src):
    # Repair dormant integer comparisons using observed phase supports. The compiler still validates all code.
    root = ast.parse(src)
    tests = [a for a in ast.walk(root) if isinstance(a, ast.Compare)]
    for i, node in enumerate(tests):
        for c in ast.walk(node):
            if isinstance(c, ast.Constant) and type(c.value) == int:
                val = c.value
                for k in range(5):
                    c.value = k
                    yield ast.unparse(root)
                c.value = val


def run_code(r, src):
    k = 0
    seq = []
    while k >= 0:
        p, _, nextrow = r["nodes"][k]
        a = invoke(src, tuple(r["r"]), tuple(p))
        seq.append(a)
        k = nextrow[a]
    return seq, r["val"][-k - 1]


def repair(rows):
    candidates = read(HERE / "policies.json")["programs"]
    checks = []
    for p in candidates:
        code0 = p["code"]
        seqs = [run_code(r, code0)[0] for r in rows]
        for src in dict.fromkeys([code0, *edits(code0)]):
            try:
                ret = [run_code(r, src) for r in rows]
            except (ValueError, TypeError, IndexError):
                continue
            record = counts(y for s, y in ret)
            checks.append(
                dict(
                    src=src,
                    score=record,
                    changes=sum(a != s for a, (s, y) in zip(seqs, ret)),
                    counterexample=next(
                        (r["idx"] for r, (s, y) in zip(rows, ret) if y < 0), None
                    ),
                )
            )
    active = [q for q in checks if q["changes"]]
    best = max(active, key=lambda z: z["score"][0] - z["score"][1])
    return dict(alternatives=checks, challenger=best)


def study(folder):
    rows = old_graph(folder)
    target = HERE / "training.json"
    if not target.exists():
        target.write_bytes(
            (json.dumps(rows, separators=(",", ":"), sort_keys=True) + "\n").encode()
        )
    assert rows == old_graph()
    universe = matrix(rows)
    found = circuit(rows, universe)
    put(HERE / "limits.json", found)
    print(found["families"], found["hard"], flush=True)
    # The repaired challenger only sees the first block of old groups.
    edited = repair([r for r in rows if fold(r["idx"]) == 0])
    put(HERE / "edited.json", edited)
    print("PATCH45", edited["challenger"], flush=True)


def fold(idx):
    t, k, i, j, a = idx
    return (retest44.TAGS.index(t) + 3 * int(k[0]) + i) % 5


if __name__ == "__main__":
    study(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
