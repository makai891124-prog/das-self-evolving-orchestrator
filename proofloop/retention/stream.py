"""Memory must be transmitted by the candidate. Nobody can query the log from the step function."""

from .audit import *
from ..summit.program import parse, run as interpret
from math import log1p, copysign
from functools import lru_cache
from statistics import mean
import ast


@lru_cache(None)
def decode(src, name):
    return parse(src, name)


def scalar(y):
    return -round(copysign(10000 * log1p(abs(y)), y))


def forward(src, x, y, t, m):
    v, mem = interpret(decode(src, "stream"), x, y, t, m)
    d = len(x)
    if (
        type(v) not in (tuple, list)
        or type(mem) not in (tuple, list)
        or len(v) != d
        or len(mem) > 2 * d + 8
    ):
        raise ValueError("output shape")
    if any(type(z) != int for z in [*v, *mem]):
        raise ValueError("integer vectors required")
    return [min(1000, max(-1000, z)) / 200 for z in v], list(mem)


def consume(src, paid, keep, mode="normal"):
    m = []
    length = 0
    for j in keep:
        y, x = paid[j]
        p, m = forward(src, rankvec(x), 0 if mode == "hide_y" else scalar(y), j, m)
        length = max(len(m), length)
    return p, m, length


def play29(task, design, rev, src, keep=None, mode="normal", extra=4):
    paid, _ = start(task, design, rev)
    # The full trace belongs to the evaluator. Only delivered packets enter the policy.
    if keep == None:
        keep = list(range(14))
    if (
        not keep
        or keep[-1] != 13
        or len(set(keep)) != len(keep)
        or min(keep) < 0
        or max(keep) > 13
    ):
        raise ValueError("last event")
    p, m, size = consume(src, paid, keep, mode)
    trail = []
    memory = []
    prefix = min(v for v, x in paid)
    seen = {tuple(x) for _, x in paid}
    duplicate = 0
    for j in range(extra):
        y, x = task.buy(p)
        paid.append((y, x))
        trail.append(tuple(round(a, 8) for a in x))
        memory.append(tuple(m))
        duplicate += int(tuple(x) in seen)
        seen.add(tuple(x))
        if j + 1 < extra:
            p, m = forward(
                src,
                rankvec(x),
                0 if mode == "hide_y" else scalar(y),
                j + 14,
                [] if mode == "wipe" else m,
            )
            size = max(size, len(m))
    if extra != 4:
        raise ValueError("unregistered budget")
    score = task.finish(paid)
    return dict(
        loss=score,
        trail=trail,
        repeats=duplicate,
        better=min(y for y, x in paid) < prefix - 1e-10,
        size=size,
        registers=memory,
    )


def development(cache):
    # Reopen one prefix per public function, tool condition and old table only.
    xy = archive(cache)
    for tag in ("bits", "tables", "bbob"):
        for off in [False, True]:
            used = set()
            for name, task, d in groups(tag, xy, off):
                if name in used:
                    continue
                used.add(name)
                yield tag, name, off, task, d


def references(rows):
    result = []
    for _, _, off, t, d in rows:
        result.append(
            [solve(k, t, False, off, d)[0] for k in ("near", "far", "chosen")]
        )
    return result


def diff(a, b):
    return int(a < b - 1e-9) - int(b < a - 1e-9)


def measure29(rows, reference, src):
    cases = []
    records = defaultdict(list)
    try:
        for (tag, name, off, t, d), base in zip(rows, reference):
            a = play29(t, d, False, src)
            b = play29(t, d, False, src, [13], "wipe")
            records[tag].append(
                dict(
                    net=[diff(a["loss"], v) for v in [*base, b["loss"]]],
                    novel=4 - a["repeats"],
                    altered=int(a["trail"] != b["trail"]),
                    benefit=diff(a["loss"], b["loss"]),
                    size=a["size"],
                )
            )
            cases.append(a["trail"])
    except Exception as e:
        return dict(error=type(e).__name__ + " " + str(e)[:65], completed=len(cases))
    stats = {}
    rates = []
    for tag, g in records.items():
        scores = list(map(sum, zip(*(r["net"] for r in g))))
        rates.append(sum(scores[:3]) / (3 * len(g)))
        stats[tag] = dict(
            n=len(g),
            net=scores,
            distinct=sum(r["novel"] for r in g),
            changed=sum(r["altered"] for r in g),
            memory=max(r["size"] for r in g),
        )
    return dict(
        quality=round(mean(rates), 7),
        minimum=round(min(rates), 7),
        tasks=stats,
        actions=sha256(json.dumps(cases).encode()).hexdigest(),
    )


def choose29(stats):
    candidates = [k for k, v in stats.items() if "error" not in v]
    if not candidates:
        return None
    return max(candidates, key=lambda k: (stats[k]["quality"], stats[k]["minimum"]))


def select_dates(src, paid):
    idx = interpret(decode(src, "probe"), [scalar(y) for y, x in paid[:13]])
    if not isinstance(idx, (tuple, list)) or not all(
        type(i) == int and 0 <= i < 13 for i in idx
    ):
        raise ValueError("dates")
    z = sorted(set(idx))
    if not 0 < len(z) < 13:
        raise ValueError("degenerate test")
    return z


def probe29(rows, actor, src):
    count = Counter()
    try:
        for tag, name, off, t, d in rows:
            paid, _ = start(t, d, False)
            drop = select_dates(src, paid)
            a = play29(t, d, False, actor)
            b = play29(t, d, False, actor, [i for i in range(14) if i not in drop])
            count["cost"] += len(drop)
            count["changed"] += int(a["trail"] != b["trail"])
            count["helped"] += int(diff(a["loss"], b["loss"]) > 0)
            count["hurt"] += int(diff(a["loss"], b["loss"]) < 0)
            count["n"] += 1
    except Exception as e:
        return dict(error=type(e).__name__ + " " + str(e)[:65], completed=count["n"])
    return dict(count)


def evolve(cache, folder):
    check()
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    book = {} if folder else read(ROOT29 / "replies.json")
    rows = list(development(cache))
    refs = references(rows)
    prior = read(ROOT29 / "prior.json")["counts"]
    old = {k: v["totals"] for k, v in prior.items() if "bits" in k}
    rounds = []
    stats = {}
    sensors = {}
    archive0 = set()
    feedback = (
        "Clearing previous extra memory changed 0/1176 paths because full histories were still visible. Last four queries in bit tasks: "
        + str(old)
    )
    task = """Invent a streaming numerical search method. Write only def stream(x,y,t,m): returning [next_point,new_memory]. You receive ONE current observation x, a list of d integers from -1000 to 1000, y its integer reward (higher better, may be negative), t its zero-based time. No old points or archive. m starts [] and only your returned memory survives. It can also be reset to [] at any t. Decide what packets to keep and how to combine them. First 14 observations are given. From t=13 to 16 your proposed point is evaluated and becomes the next observation. Aim to improve the maximum reward. Some domains take signs only, so repeats waste budget. Other domains use nearest unused rows or continuous vectors. Both outputs must be flat lists of integers. Point length d, clipped. Memory length at most 2*d+8. Stick to short valid Python with //, %, conditionals and list comprehensions. No floats, imports, helper functions, powers or randomness. Up to 18 lines."""
    for t in range(4):
        ids = []
        for j, aim in enumerate(
            [
                "Invent an optimizer particularly for the sign-only failures.",
                "Use a distinct representation that transfers across all tasks.",
                "Challenge the previous approach. Seek simple persistent evidence.",
            ]
        ):
            name = "a%d_%d" % (t, j)
            src = request(
                folder,
                book,
                name,
                task + " " + aim + " Previous feedback: " + feedback,
                29580 + 10 * t + j,
                395,
                [0.22, 0.45, 0.66][j],
            )
            v = measure29(rows, refs, src)
            if "error" not in v:
                v["repeat"] = v["actions"] in archive0
                archive0.add(v["actions"])
            stats[name] = v
            ids.append(name)
            print(name, v, flush=True)
        k = choose29(stats)
        feedback = (
            "Results net wins over local, far, old vector rule, and erasing memory. Distinct is new points out of 4*n, changed counts effects of memory. "
            + json.dumps(
                [{n: v for n, v in stats[j].items() if n != "actions"} for j in ids]
            )
        )
        if k and not all(stats[j].get("repeat", False) for j in ids):
            feedback += " Best so far: " + book[k]["text"]
        q = "p%d" % t
        prompt = """Design a falsification experiment for an online optimizer. Write def probe(y): returning a list of distinct indices of historical observations to DELETE before its next decision. y contains the 13 past integer rewards, higher is better. Delete at least 1 and at most 12. Choose an informative subset that should expose whether retained history affects future performance. Current observation always stays. No imports, no floats. Return a single short Python function. """
        exp = request(
            folder,
            book,
            q,
            prompt + "Prior diagnostics: " + str(sensors)[-580:],
            29670 + t,
            215,
            0.26 + 0.14 * t,
        )
        sensors[q] = probe29(rows, book[k]["text"], exp) if k else {"error": "no actor"}
        print(q, sensors[q], k, flush=True)
        rounds.append(dict(ids=ids, choice=k, probe=q))
    if not k:
        print("no eligible programs, preserve failures for re-induction", flush=True)
    put(ROOT29 / "replies.json", book)
    put(
        ROOT29 / "generations.json",
        dict(traces=stats, rounds=rounds, probes=sensors, selected=k),
    )


if __name__ == "__main__":
    evolve(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
