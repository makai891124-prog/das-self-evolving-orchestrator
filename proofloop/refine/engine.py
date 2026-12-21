"""A compositional checker. Generation never determines whether a proof is valid."""

from .grow import *
from ..renew_paths import predict, encode, hit
from ..renew.replay import step
from ..renew.boxes import MAX, prove, scope, possible
from itertools import permutations
from ..consequence.meter import stamp
from time import perf_counter_ns
from statistics import median
from random import Random


def verify(spec):
    if len(spec) != len(SOURCES):
        raise ValueError("bad registry")
    rules = {}
    for s, row in zip(SOURCES, spec):
        if len(row) != 2:
            raise ValueError("channel")
        for side, terms in enumerate(row):
            if terms and obligation(s, side, terms) != None:
                raise ValueError("unsafe predicate")
            # Syntactic independence from changing feedback after a zero action.
            fixed = tuple(
                fun(g)
                for g in terms
                if side
                or not {
                    n.id for n in ast.walk(parsed(g)) if isinstance(n, ast.Name)
                }.intersection(("y", "b"))
            )
            rules[s, side] = (tuple(fun(g) for g in terms), fixed)
    return rules


@lru_cache(None)
def initialize():
    return verify(read(HERE / "learned.json")["rules"]), setup()


@lru_cache(None)
def revised():
    return verify(read(HERE / "refit.json")["rules"])


@lru_cache(65000)
def part(word, source, side, v):
    if "Y" in word:
        full, fixed = revised()[source, side]
        word = word.replace("Y", "X")
    else:
        full, fixed = initialize()[0][source, side]
    x, y, a, b, t, d, k = v
    for op in word:
        if op == "I":
            if any(f(v) for f in full):
                return True
            continue
        if op not in "EX":
            raise ValueError("not a verification combinator")
        valid = True
        for D in range(d, min(d + 1, LIMIT) + 1):
            try:
                j = e.decide(source, x, y, a, b, t, D, k) if t else k
            except Exception:
                return False
            if j == -1:
                continue
            if (
                op == "X"
                and j == 0
                and any(f((x, y, a, b, t + 1, D, k)) for f in fixed)
            ):
                continue
            valid = False
            break
        if valid:
            return True
    return False


def intrinsic(word, key, p):
    if not word:
        return False
    s, r, k = key
    x, y, a, b, t, u, c, h, d = p
    if not c and not part(word, s, 0, (x, y, a, b, t, d, k)):
        return False
    return h == 1 or part(word, r, 1, (0, 0, 0, 0, u, d, k))


def query(word, key, p):
    if word == "walk":
        return False
    if word == "tree":
        table, tree = initialize()[1]
        return (
            hit(table, key, p) or bool(predict(tree, encode(key, p))) and exact(key, p)
        )
    if word == "guards":
        return hit(initialize()[1][0], key, p) or exact(key, p)
    if word.endswith("+"):
        return intrinsic(word[:-1], key, p) or exact(key, p)
    return intrinsic(word, key, p)


def require(key, p):
    if (
        len(key) != 3
        or any(t not in SOURCES for t in key[:2])
        or type(key[-1]) != int
        or not 0 <= key[-1] <= 6
    ):
        raise ValueError("wrong controller")
    if len(p) != 9 or any(type(n) != int or not 0 <= n <= h for n, h in zip(p, MAX)):
        raise ValueError("bad state")
    if max(p[4:6]) >= LIMIT:
        raise ValueError("clock out of bounds")


def entry(word, key, p):
    """Prove from a current paid state, without a suffix or the original comparisons."""
    require(key, p)
    if "Y" in word:
        revised()
    else:
        initialize()
    return bool(query(word, key, p))


def clear():
    for f in (scope, possible, prove, part, e.decide):
        f.cache_clear()


def generate(cache):
    owed, _ = debt(cache)
    rounds = []
    base = []
    for size in (1, 2, 3):
        keys = ["".join(a) for a in permutations("IEX", size)]
        scores = {m: sum(intrinsic(m, k, p) for k, p in owed) for m in keys}
        rounds.append(scores)
        # Keep the shortest programs maximizing independent confirmations.
        if max(scores.values()) > max(
            [v for z in rounds[:-1] for v in z.values()] + [0]
        ):
            base.extend(m for m, n in scores.items() if n == max(scores.values()))
        if max(scores.values()) == len(owed):
            break
    return rounds, list(
        dict.fromkeys(
            ["walk", "+", "tree", "guards", "I", "E", "X"]
            + base
            + [b + "+" for b in base]
        )
    )


def check_bank(g):
    # Every B event preserves x and a by the zero purchase. Check real traces too.
    for tag, obj in g.items():
        for _, _, w in obj["rows"]:
            for path in w.values():
                if path[1][0] != 0 or min(path[1]) < 0:
                    raise ValueError("outside evolution law")


def checked(g):
    for group in g:
        check_bank(group)
    items = list(points(*g))
    for label, key, p, tail in items:
        require(key, p)
        d = p[-1]
        for D, row in tail:
            if not d <= D <= d + 1 or row[0].x or row[0].a:
                raise ValueError("domain drift")
            d = D
    return items


def sample(items):
    """A witnessed incremental change is definitive. Finite quiet is inconclusive."""
    material = []
    for label, key, p, tail in items:
        states = []
        values = []
        for event in tail:
            states.append(p)
            p, diff, _ = step(key, p, event)
            values.append(diff)
        last = max([i + 1 for i, d in enumerate(values) if any(d)] + [0])
        material.append((key, states, last))
    return material


def review(material, modes):
    rows = {m: Counter() for m in modes}
    for key, states, last in material:
        times = {}
        for m in modes:
            t = next((i for i, p in enumerate(states) if query(m, key, p)), len(states))
            if t < last:
                raise ValueError(("false confirmation", m, t, last))
            times[m] = t
        for m, t in times.items():
            r = rows[m]
            r["paths"] += 1
            r["proof"] += int(t < len(states))
            r["visits"] += t
            r["after"] += len(states) - t
            r["later"] += int(t > times["+"])
            r["earlier"] += int(t < times["+"])
            r["lost_steps"] += max(0, t - times["+"])
            r["saved_steps"] += max(0, times["+"] - t)
    return rows


def cost(word, items):
    count = []
    # The consumer needs the three final balances. It terminates at a valid joint proof.
    for label, key, p, tail in items:
        u = v = w = 0
        for event in tail:
            if word != "walk" and query(word, key, p):
                break
            p, (r, s, t), _ = step(key, p, event)
            u += r
            v += s
            w += t
        count.append((u, v, w))
    return count


def measure_live(items, modes, n):
    # Keep the actual policy's action cache equally warm for all methods.
    initialize()
    clear()
    reference = cost("walk", items)
    rng = Random(2316458)
    logs = {m: [] for m in modes}
    for i in range(n):
        order = list(modes)
        rng.shuffle(order)
        for m in order:
            for f in (scope, possible, prove, part):
                f.cache_clear()
            row = []
            for repeat in range(2):
                start = perf_counter_ns()
                before = stamp()
                result = cost(m, items)
                cycles = stamp() - before
                row.extend([cycles, perf_counter_ns() - start])
                if result != reference:
                    raise ValueError("wrong consumer result")
            logs[m].append(row)
    return logs


def choose(logs, rows):
    scores = {m: [median(col) for col in zip(*v)] for m, v in logs.items()}
    # Empirical opportunity cost: how much further did the payer have to run?
    # A return in a fictitious unit cannot trade off a missed proof.
    vectors = {m: [r["visits"], r["later"], *scores[m]] for m, r in rows.items()}

    def dominates(a, b):
        return a != b and all(x <= y for x, y in zip(a, b))

    front = [
        m
        for m, x in vectors.items()
        if not any(dominates(y, x) for y in vectors.values())
    ]
    winners = []
    for j in (3, 5):
        # Surface choices separately for ledger-only and no-delay consumers.
        winners.append(
            [
                min(front, key=lambda m: (vectors[m][j], m)),
                min(
                    (m for m in front if not rows[m]["later"]),
                    key=lambda m: (vectors[m][j], m),
                ),
            ]
        )
    return dict(scores=scores, front=front, winners=winners)


def panel(cache):
    rounds, modes = generate(cache)
    print("search", rounds, flush=True)
    report = []
    for tag in ("economy", "society", "field", "continuation"):
        items = checked(recover(cache, tag))
        rows = review(sample(items), modes)
        logs = measure_live(items, modes, 3)
        analysis = choose(logs, rows)
        print(
            tag,
            analysis["winners"],
            [(k, r["later"], r["earlier"]) for k, r in rows.items()],
            flush=True,
        )
        report.append(dict(tag=tag, results=rows, costs=logs, choice=analysis))
    total = {m: sum((r["results"][m] for r in report), Counter()) for m in modes}
    for r in total.values():
        r.setdefault("later", 0)
    observations = {m: [z for r in report for z in r["costs"][m]] for m in modes}
    plan = choose(observations, total)
    print(plan, flush=True)
    put(
        HERE / "portfolio.json",
        dict(rounds=rounds, modes=modes, training=report, decision=plan),
    )


if __name__ == "__main__":
    panel(Path(sys.argv[2]))
