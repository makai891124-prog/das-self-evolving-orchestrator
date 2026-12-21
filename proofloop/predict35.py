"""Can a rule fitted to historical full-language labels skip every call for a pair?"""

from .words35 import *
from dataclasses import fields


def visible(pos, x, y):
    # Enumerate comparisons by field type, without objective, domain or action outcomes.
    data = {
        s
        + "."
        + field.name: (
            rankvec(z.proposal) if field.name == "proposal" else getattr(z, field.name)
        )
        for s, z in zip(("a", "b"), (x, y))
        for field in fields(z)
    }
    result = {"step": pos}
    for (ka, a), (kb, b) in combinations(data.items(), 2):
        key = ka + " vs " + kb
        if isinstance(a, list) != isinstance(b, list):
            continue
        if isinstance(a, list):
            for name, op in [
                ("less", lambda u, v: u < v),
                ("greater", lambda u, v: u > v),
                ("different", lambda u, v: u != v),
            ]:
                result[key + " " + name] = sum(op(u, v) for u, v in zip(a, b))
        else:
            result[key] = int(a > b) - int(a < b)
    return result


def collect(tag, cache, old):
    chosen = read(ROOT / "choice.json")["by_domain"][tag]["selected"]
    f = policies()[0]
    for batch, off in product([0, 1] if old else [6, 7], [False, True]):
        for name, u, h, groups, _ in (v34.fresh if old else new)(
            tag, batch, off, cache
        ):
            p = play(f, h, None, 0, True)[0]
            proj = table(chosen, adapter(h[3]))
            for j, k, r, a, b, _ in boundaries(f, p, groups[0], groups[1][1]):
                if s := next(cases(a, b), None):
                    z = visible(*s)
                    yield z, [tag, batch, off, name, u, j, k], (f, r, *s, proj)


def summarize(rows):
    examples = []
    for z, loc, inputs in rows:
        w = witness(*inputs)
        good = not encode(w)
        if good:
            good = bool(exhaustive(w)[0]["same"])
        examples.append((z, loc, good))
    return examples


def learn(data):
    # Learn one maximal pure leaf in a language of zero to two threshold conditions.
    pool = {}
    target = sum(1 << i for i, (_, _, v) in enumerate(data) if v)
    all_rows = (1 << len(data)) - 1
    pool[all_rows] = []
    for key in data[0][0]:
        groups = Counter()
        for i, (z, _, _) in enumerate(data):
            groups[z[key]] |= 1 << i
        prefix = 0
        for cut in sorted(groups)[:-1]:
            prefix |= groups[cut]
            for ids, op in [(prefix, "<="), (all_rows ^ prefix, ">")]:
                pool.setdefault(ids, [[key, op, cut]])
    size = 0
    rule = None
    scans = 0
    for a, b in combinations(pool, 2):
        ids = a & b
        scans += 1
        if not ids & ~target and ids.bit_count() > size:
            size = ids.bit_count()
            rule = pool[a] + pool[b]
    return dict(
        count=len(data), positive=target.bit_count(), scans=scans, rule=rule, hits=size
    )


def decide(rule, z):
    return rule is not None and all((z[k] <= c) == (op == "<=") for k, op, c in rule)


def run(tag, cache, old):
    if old:
        examples = summarize(collect(tag, cache, True))
        put(cache / ("predict_" + tag + ".json"), examples)
        print(tag, learn(examples))
    else:
        study = read(ROOT / "skip.json")
        rows = list(collect(tag, cache, False))
        results = {}
        # Materialize witnesses now. Each objective resets at every trial.
        selected = [
            (z, loc, inputs)
            for z, loc, inputs in rows
            if any(decide(study[k]["rule"], z) for k in (tag, "global"))
        ]
        labels = summarize(selected)
        for k in (tag, "global"):
            chosen = [(loc, g) for z, loc, g in labels if decide(study[k]["rule"], z)]
            results[k] = dict(
                n=len(rows),
                claims=len(chosen),
                false=[loc for loc, g in chosen if not g],
            )
        print(tag, [(k, q["claims"], len(q["false"])) for k, q in results.items()])
        put(ROOT / ("skip_" + tag + ".json"), results)


if __name__ == "__main__":
    cache = Path(sys.argv[2])
    if sys.argv[1] == "train":
        rows = {tag: read(cache / ("predict_" + tag + ".json")) for tag in TAGS}
        rows["global"] = sum(rows.values(), [])
        d = {k: learn(v) for k, v in rows.items()}
        if d["global"]["positive"] != 634:
            raise ValueError("labels")
        put(ROOT / "skip.json", d)
        print(d)
    else:
        run(sys.argv[1], cache, len(sys.argv) > 3)
