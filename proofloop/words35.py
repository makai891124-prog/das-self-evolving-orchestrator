"""Exploratory extension after the preregistered trial. Exhaust the remaining language."""

from .behavior.blind import *


def exhaustive(w):
    f, r, pos = w["f"], w["r"], w["pos"]
    task = r[3]
    names = list(actions())
    task.reset()
    memo = {}
    exact = set()
    intern = {}
    count = Counter()
    values = set()

    @lru_cache(None)
    def edits(q, left):
        return tuple(tuple(perturb(k, list(q), left)) for k in names)

    @lru_cache(None)
    def visit(t, pt, ceiling, paid, q):
        if t == 4:
            values.add(paid)
            return ("pay", paid)
        count["states"] += 1
        children = []
        for query in edits(q, 4 - t):
            exact.add(query)
            count["edges"] += 1
            index = (
                tuple(map(w["proj"].__getitem__, rankvec(query)))
                if w["proj"]
                else query
            )
            if index not in memo:
                obj, z = task.buy(list(query))
                memo[index] = (-obj, z)
            reward, z = memo[index]
            if t < 3:
                m, p = advance(f, 14 + t, [list(pt), ceiling], reward, z)
                nxt = tuple(m[0]), m[1], tuple(p)
            else:
                nxt = (), 0, ()
            children.append(visit(t + 1, nxt[0], nxt[1], max(paid, reward), nxt[2]))
        node = tuple(children)
        return intern.setdefault(node, len(intern))

    def start(s):
        return visit(pos + 1, tuple(s.point), s.ceiling, s.paid, tuple(s.proposal))

    a, b = map(start, (w["x"], w["y"]))
    by_id = {v: k for k, v in intern.items()}

    def read_word(node, word):
        for j in word:
            node = by_id[node][j]
        return node[1]

    n = 3 - pos
    for node, profile in zip((a, b), w["seq"]):
        if [
            read_word(node, (i,) + (0,) * (n - 1)) for i in range(len(names))
        ] != profile:
            raise ValueError("first letter mismatch")
    counter = None
    for m in range(1, n + 1):
        # Find the first distinguishing word with this many unrestricted slots.
        if a == b or counter:
            break
        for word in product(range(len(names)), repeat=m):
            rest = word + (0,) * (n - m)
            u, v = read_word(a, rest), read_word(b, rest)
            if u != v:
                counter = dict(prefix=[names[j] for j in word], ranks=order([u, v]))
                break
    if bool(counter) == (a == b):
        raise ValueError("invalid witness")
    count.update(
        n=1,
        words=len(names) ** n,
        projected=len(memo),
        memo=len(exact),
        classes=len(intern),
        same=int(a == b),
        active=int(a == b and len(values) > 1),
        length=n,
    )
    count["depth_" + str(n)] += 1
    if counter:
        count["fail_" + str(len(counter["prefix"]))] += 1
    visit.cache_clear()
    edits.cache_clear()
    return count, counter


def run(tag, cache, old):
    if seal35() != read(ROOT / "freeze.json"):
        raise ValueError("seal")
    study = read(ROOT / "choice.json")
    chosen = study["by_domain"][tag]["selected"]
    results = {}
    for batch, off in product([0, 1] if old else [4, 5], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        record = read(ROOT / (("history_" if old else "") + tag + ".json"))[key]
        prior = (record if old else record["checks"])["stats"]
        log = []
        totals = Counter()
        for loc, w in stream(tag, cache, batch, off, chosen, v34.fresh if old else new):
            if encode(w):
                continue
            stats, counter = exhaustive(w)
            totals.update(stats)
            if counter:
                log.append([loc, counter])
        if totals["n"] != prior["same"] or len(log) < prior["revoked"]:
            raise ValueError("wrong extension")
        print(tag, key, totals["n"], totals["same"], totals["active"], flush=True)
        results[key] = dict(stats=totals, counterexamples=log)
    put(ROOT / (("oldwords_" if old else "words_") + tag + ".json"), results)


if __name__ == "__main__":
    run(sys.argv[1], Path(sys.argv[2]), len(sys.argv) > 3)
