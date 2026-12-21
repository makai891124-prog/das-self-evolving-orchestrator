"""Memory is opaque to the harness. Only bounded values cross the interpreter."""

from .origin import *
from functools import lru_cache
import ast


def bound(m, d):
    # Count structure as well as leaves. Reject aliases with cycles, huge trees and non-data.
    count = 0

    def walk(v, h=0):
        nonlocal count
        count += 1
        if count > 6 * d + 56 or h > 8:
            raise ValueError("state budget")
        if type(v) in (list, tuple):
            for w in v:
                walk(w, h + 1)
        elif type(v) == dict:
            for k, w in v.items():
                walk(k, h + 1)
                walk(w, h + 1)
        elif type(v) not in [bool, int] or abs(v) > 10**9:
            raise ValueError("bad state leaf")

    walk(m)
    return count


def step(f, x, y, t, m):
    state, q = interpret(f, x, y, t, m)
    n = bound(state, len(x))
    if (
        type(q) not in (list, tuple)
        or len(q) != len(x)
        or any(type(k) != int for k in q)
    ):
        raise ValueError("proposal must be integer list of length d")
    return state, [max(-1000, min(1000, k)) / 200 for k in q], n


def trial(f, row, mem=None, change=None, wipe=False, record=False):
    tag, label, off, task, d, rev = row
    paid, _ = start(task, d, rev)
    seen = {tuple(x) for y, x in paid}
    prefix = [scalar(y) for y, x in paid]
    if change is None:
        order, ys = list(range(14)), prefix
    else:
        order, ys = change
    m = [] if mem is None else mem
    path = []
    high = dup = 0
    for t in range(18):
        if t < 14:
            j = order[t]
            x = paid[j][1]
            y = ys[t]
        else:
            v, x = paid[t]
            y = scalar(v)
        m, q, n = step(f, rankvec(x), y, t, [] if wipe else m)
        high = max(high, n)
        if 13 <= t < 17:
            v, z = task.buy(q)
            dup += int(tuple(z) in seen)
            seen.add(tuple(z))
            paid.append((v, z))
            path.append(tuple(round(k, 8) for k in z))
    return dict(
        loss=task.finish(paid), path=path, memory=m, dup=dup, peak=high, prefix=prefix
    )


def train(cache):
    rows = fitrows(cache)
    return [r for j, r in enumerate(rows) if j % 3 == 0] + [
        ("bits", k, o, t, d, rev)
        for _, k, o, t, d, rev in list(extra(False, False, 0))[::4]
    ]


def grade(src, rows, refs):
    try:
        f = decode(src, "step")
        history = []
        marks = defaultdict(list)
        for row, ref in zip(rows, refs):
            r = trial(f, row)
            history.append(r)
            marks[row[0]].append([diff(r["loss"], v) for v in ref] + [4 - r["dup"]])
        sig = sha256(json.dumps([r["path"] for r in history]).encode()).hexdigest()
        scores = {tag: list(map(sum, zip(*rr))) for tag, rr in marks.items()}
        values = [sum(scores[tag][:3]) / (3 * len(rr)) for tag, rr in marks.items()]
        return dict(
            scores=scores,
            minimum=round(min(values), 6),
            average=round(mean(values), 6),
            peak=max(r["peak"] for r in history),
            signature=sig,
        )
    except Exception as e:
        return dict(error=type(e).__name__ + " " + str(e)[:64])


def challenge(f, y):
    indices, values = interpret(f, y)
    if (
        type(indices) not in (tuple, list, range)
        or len(indices) != len(y)
        or any(type(a) != int for a in indices)
        or sorted(indices) != list(range(len(y)))
    ):
        raise ValueError("expected index permutation")
    if (
        type(values) not in (tuple, list)
        or len(values) != len(y)
        or any(type(a) != int or abs(a) > 1000000 for a in values)
    ):
        raise ValueError("reward array")
    # A replay must be observationally equivalent for a policy based on the unordered weak order.
    u = [y[j] for j in indices]
    if any((a > b) != (v > w) for a, v in zip(u, values) for b, w in zip(u, values)):
        raise ValueError("labels changed ranks")
    return list(indices), list(values)


def attack(src, rows, actor):
    try:
        probe = decode(src, "challenge")
        summary = Counter()
        for row in rows:
            ref = trial(actor, row)
            alt = challenge(probe, ref["prefix"])
            stress = trial(actor, row, change=alt)
            summary.update(delta([ref], [stress]))
            summary["modified"] += int(alt != (list(range(14)), ref["prefix"]))
        return dict(summary)
    except Exception as e:
        return dict(error=type(e).__name__ + " " + str(e)[:64])


def evolve(cache, gpu=None):
    preserved()
    if gpu:
        gpu.mkdir(parents=True, exist_ok=True)
    book = {} if gpu else read(HOME / "model.json")
    rows = train(cache)
    refs = references([r[:-1] for r in rows])
    old = read(HOME / "origin.json")
    observations = (
        "Previous stress replay caused %s different paths but only +%s/-%s score changes. Swapping state between designs of same problem preserved %s of the changes. On binary tasks older rule lost 161 vs won 16 against a local rival."
        % (
            old["actions"]["stress"]["path"],
            old["actions"]["stress"]["positive"],
            old["actions"]["stress"]["negative"],
            old["changed_only"]["kept_other_seed"],
        )
    )
    actor = """Invent a streaming optimizer. Write ONLY def step(x,y,t,m): returning (next_memory, query). You design memory freely. m starts [] then is your previous next_memory. It can contain nested lists, tuples and ints, up to 6*d+56 total nodes. x is a LIST of d integer coordinates (-1000..1000). y is ONE integer reward, higher is better (often negative). t=0..17. The first 14 samples are given. After t=13,14,15,16 the query is bought and fed back. Always return an integer list query of length d=len(x), clipped by caller to [-1000,1000]. Aim to beat all prior rewards. Repeated queries waste budget. Some domains use only coordinate SIGNS, some use continuous targets. No helpers. No imports. No float. Avoid append and subscript mutation of nested lists. Keep under 18 lines. """
    adversary = """Write ONLY def challenge(y): invent a counterexample to a streaming optimizer that implicitly assumes presentation order or absolute reward levels. You receive a list of 14 integer rewards. Return TWO lists (indices, values). indices must be a permutation of range(14), defining the order in which the same records are shown. values must be the rewards in THAT new order, or any integer transformation preserving the rankings and ties of those rewards. Bound output values to +/-1000000. Use only simple Python, no imports, no lambda, no keyword arguments. Aim to expose failures in the actor. """
    cards = {}
    probes = {}
    panel = []
    leader = None
    feedback = observations
    for it in range(5):
        ids = []
        for j, goal in enumerate(
            [
                "Prioritize the binary tasks, make small useful changes.",
                "Seek a representation robust to misleading reward magnitudes.",
                "Improve the previous leader with a different temporal mechanism.",
            ]
        ):
            key = f"m{it}{j}"
            txt = request(
                gpu,
                book,
                key,
                actor + goal + " Feedback: " + feedback,
                30100 + it * 10 + j,
                485,
                [0.17, 0.38, 0.61][j],
            )
            val = grade(txt, rows, refs)
            cards[key] = val
            ids.append(key)
            print(key, val, flush=True)
        valid = [k for k in cards if "error" not in cards[k]]
        if valid:
            leader = min(
                valid,
                key=lambda k: (
                    -cards[k]["minimum"],
                    -cards[k]["average"],
                    cards[k]["peak"],
                    k,
                ),
            )
        problem = book[leader]["text"] if leader else observations
        name = "f" + str(it)
        exp = request(
            gpu,
            book,
            name,
            adversary
            + " Current optimizer: "
            + problem[:1300]
            + " Previous trials "
            + str(probes)[-510:],
            30200 + it,
            345,
            0.27 + it * 0.09,
        )
        probes[name] = (
            attack(exp, rows, decode(book[leader]["text"], "step"))
            if leader
            else dict(error="missing actor")
        )
        print(name, probes[name], leader, flush=True)
        panel.append(dict(choices=ids, leader=leader, probe=name))
        feedback = (
            "Net wins vs near, far, old, and novel counts: "
            + str(
                [
                    {k: v for k, v in cards[n].items() if k not in ["signature"]}
                    for n in ids
                ]
            )
            + " Best so far or failure: "
            + problem[:1180]
            + " Challenge result "
            + str(probes[name])
        )
    put(HOME / "model.json", book)
    put(
        HOME / "cycles.json",
        dict(rounds=panel, candidates=cards, experiments=probes, leader=leader),
    )


if __name__ == "__main__":
    evolve(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
