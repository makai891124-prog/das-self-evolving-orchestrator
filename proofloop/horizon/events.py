"""Replay only purchased observations to the policy. Labels stay on the audit side."""

from pathlib import Path
from functools import lru_cache
from dataclasses import dataclass
from ..consequence.history import (
    jobs,
    resolve,
    EARLY,
    LATE,
    read,
    put,
    hash_of,
    LOCAL,
    HERE as PREVIOUS,
)
from ..consequence.panel import paid, play, pairs
from ..consequence.economy import active
from ..summit.program import parse, run

ROOT = Path(__file__).resolve().parent
LEGACY = read(PREVIOUS / "policy.json")
PRICES = LEGACY["stages"][-1]["fees"]
JOBS = jobs()
# Each stream uses every seed once per direction, eight tasks per decision.
BLOCKS = [
    tuple(range(i, i + 4)) + tuple(range(i + 32, i + 36)) for i in range(0, 32, 4)
]


def old(folder):
    out = []
    for tag in ("r", "p", "s", "confirmation"):
        d = read(PREVIOUS / (tag + ".json"))
        records = {}
        for name in d["order"]:
            path = (
                folder
                / ("four" if tag == "confirmation" else "unseen")
                / (name + ".json")
            )
            rows = read(path)["rows"]
            if len(rows) != 64 or hash_of(rows) != d["sources"][name]["trace"]:
                raise ValueError("source mismatch")
            records[name] = dict(rows=rows, telemetry=d["telemetry"][name])
        out.append(records)
    return out


def autopsy(groups):
    data = {k: v for group in groups[:3] for k, v in group.items()}
    base = active(data, 14, False, PRICES, 0, LEGACY["repairs"]["r1_3"])
    debt = base[8]
    decomposition = [base[6], -base[7], base[4] + base[7]]
    if [debt, *decomposition] != [1302, 56054, -585546, -19752]:
        raise ValueError("repair receipt")
    group = groups[-1]
    details = []
    for name, r in group.items():
        rows = r["rows"]
        ab = pairs(rows, JOBS[23], True)
        costs = []
        for k in range(1, 6):
            x, y, *_ = paid(rows, ab, k, PRICES)
            costs.append([sum(x), sum(y)])
        results = [
            sum(play(rows[i], ab[i], 1) - play(rows[i], ab[i], j) for i in LATE)
            for j in range(7)
        ]
        details.append(
            dict(
                name=name,
                doses=costs,
                choices=results,
                informative=sum(ab[i][0] != ab[i][1] for i in EARLY),
            )
        )

    def pick(x, y):
        return 3 if x == y else (6 if x > y else 0)

    tests = {}
    for k in range(1, 6):
        for scaled in (False, True):
            choices = []
            for v in details:
                x, y = v["doses"][k - 1]
                choices.append(pick(x * (6 - k), y * k) if scaled else pick(x, y))
            tests[str((k, scaled))] = [
                choices,
                [
                    sum(
                        details[(i + j) % len(details)]["choices"][c]
                        for i, c in enumerate(choices)
                    )
                    for j in range(len(details))
                ],
            ]
    if tests["(1, False)"][1][:2] != [3623, -35972]:
        raise ValueError("transfer receipt")
    return dict(debt=debt, components=decomposition, pilots=details, rotations=tests)


@dataclass(frozen=True)
class Event:
    loss: int
    cycles: int
    calls: int
    tools: int
    x: int
    y: int
    a: int
    b: int


def allot(k, u, v, limit):
    # Remove a proportional suffix until the common predicted CPU ceiling is met.
    for q in range(6, -1, -1):
        i = (k * q + 3) // 6
        if limit is None or i * u + (q - i) * v <= limit:
            return i, q - i
    raise ValueError("bad budget")


def event(rows, ids, ab, k, price, limit):
    loss = cycles = calls = tools = x = y = a = b = 0
    for i in ids:
        l, r = ab[i]
        p, q = allot(k, price[l], price[r], limit)
        dl, dr = rows[i][2][l], rows[i][2][r]
        cycles += price[l] * p + price[r] * q
        calls += p + q
        tools += p * (l not in LOCAL) + q * (r not in LOCAL)
        if l == r:
            loss += dl[0][p + q]
        else:
            loss += min(dl[0][p], dr[0][q])
            x += dl[1][p]
            y += dr[1][q]
            a += p
            b += q
    return Event(loss, cycles, calls, tools, x, y, a, b)


def bank(group, job, withdraw, cap=False):
    out = []
    for obj in group.values():
        rows = obj["rows"]
        if isinstance(job, int):
            ab = pairs(rows, JOBS[job], withdraw)
        else:
            ab = [(job, job)] * len(rows)
        if withdraw and any(t not in LOCAL for pair in ab for t in pair):
            raise ValueError("external call")
        price = {k: v[2] for k, v in obj["telemetry"]["actions"].items()}
        limit = 6 * price["field4"] if cap else None
        out.append(
            [
                [event(rows, block, ab, k, price, limit) for k in range(7)]
                for block in BLOCKS
            ]
        )
    return out


def routes(tables, step=1):
    for start in range(len(tables)):
        yield [
            (d, b)
            for d in range(len(tables))
            for b in tables[(start + d * step) % len(tables)]
        ]


@lru_cache(256)
def compile_rule(s):
    return parse(s, "use")


@lru_cache(65536)
def decide(s, x, y, a, b, t, d, k):
    v = run(compile_rule(s), x, y, a, b, t, d, k)
    if type(v) != int or not -1 <= v <= 6:
        raise ValueError("bad action")
    return v


def act(route, s, k, reset=False, blank=False):
    x = y = a = b = t = 0
    origin = 0
    closed = False
    for n, (domain, block) in enumerate(route):
        if reset and domain != origin:
            x = y = a = b = t = 0
            origin = domain
            closed = False
        if t == 0:
            j = k
        elif not closed:
            j = decide(
                s, *((0, 0, 0, 0) if blank else (x, y, a, b)), t, domain - origin, k
            )
            closed = j < 0
        j = 0 if closed else j
        obs = block[j]
        # No hidden regret or future metadata flows to the proposal.
        x += obs.x
        y += obs.y
        a += obs.a
        b += obs.b
        t += 1
        yield n, domain, j, closed, obs, block[0]


def balance(events):
    # A first purchase is distinct from the value added by using the memory.
    rows = list(events)
    cost = 0
    diff = []
    memory = []
    work = []
    stop = None
    for i, d, j, end, obs, ref in rows:
        if end and stop is None:
            stop = i
        cost += obs.cycles
        diff.append(ref.loss - obs.loss)
        memory.append(diff[-1] if i else 0)
        work.append(obs.cycles - ref.cycles)
    return dict(
        g=diff,
        m=memory,
        c=work,
        stop=stop,
        cycles=cost,
        loss=sum(e[4].loss for e in rows),
        calls=sum(e[4].calls for e in rows),
        tools=sum(e[4].tools for e in rows),
        actions=[e[2] for e in rows],
    )
