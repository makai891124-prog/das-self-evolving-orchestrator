"""One reading before motion or after motion, holding the graph and goals fixed."""

from .horizons import *
from .codes import search, verify
from collections import Counter, defaultdict


def join(P, Y):
    return sorted((v for v, _ in joins(dict.fromkeys(P), Y)), reverse=True)


def requirement(P, y, v):
    bands = set()
    for w in bad_sets(P, v):
        z = tuple(sorted({y[k] for k in w}))
        if len(z) <= 1:
            return None
        bands.add(z)
    return tuple(sorted(bands))


def test_early(G, F, i, v, c):
    return all(
        any(all(F[q][k] >= v[k] for k in part) for j in G[i] | {i} for q in G[j] | {j})
        for part in laws([c.get(z, 0) for z in F[i]])
    )


def run(path):
    data = generate(path)
    report = {}
    tasks = defaultdict(list)
    for name, G, F, T in data:
        one = [tuple(front(F[q] for q in e | {i})) for i, e in enumerate(G)]
        at = defaultdict(dict)
        for i, v, j, req in T:
            at[i][v] = req
        counts = Counter()
        samples = {}
        for i, e in enumerate(G):
            nodes = e | {i}
            first = one[i]
            initial = join(first, F[i])
            if initial != list(first):
                counts["one_move_early"] += 1
            fixed = list(front(v for j in nodes for v in one[j]))
            ideal = tuple(map(max, zip(*fixed)))
            if ideal in fixed:
                if at.get(i):
                    raise ValueError("already complete")
                continue
            early = join(fixed, F[i])
            late = list(front(fixed + list(at[i])))
            both = join(late, F[i])
            single = list(front(early + late))
            delayed = list(front(v for j in nodes for v in join(one[j], F[i])))
            together = list(
                front(v for j in nodes for v in join(one[j], list(zip(F[i], F[j]))))
            )
            kinds = dict(
                fixed=fixed,
                early=early,
                late=late,
                single=single,
                delayed=delayed,
                together=together,
                both=both,
            )
            for k, B in kinds.items():
                if B != fixed:
                    counts[k + "_starts"] += 1
                counts[k + "_new"] += sum(not covers(fixed, v) for v in B)
                counts[k + "_regret"] += int(depth(B) < depth(fixed))
                if not all(covers(both, v) for v in B):
                    raise ValueError("lost")
                if depth(B) > depth(fixed):
                    raise ValueError("lost fallback")
            for k, h in [
                ("early", "delayed"),
                ("early", "late"),
                ("late", "early"),
                ("both", "together"),
                ("both", "single"),
                ("together", "single"),
                ("single", "together"),
            ]:
                key = k + "_outside_" + h
                for v in kinds[k]:
                    if not covers(kinds[h], v):
                        counts[key] += 1
                        if key not in samples:
                            samples[key] = dict(
                                i=i, target=v, initial=F[i], rival=kinds[h]
                            )
            if not all(covers(early, v) for v in delayed):
                raise ValueError("delayed")
            if not all(covers(together, v) for v in late + delayed):
                raise ValueError("two observations")
            for kind, B in [
                ("early", early),
                ("one_read", single),
                ("old_flexible", late),
                ("arrival", late),
            ]:
                for v in B:
                    if covers(fixed, v):
                        continue
                    rules = set(at[i].get(v, ())) if kind != "early" else set()
                    # A point dominated by a late guarantee but absent from the late
                    # frontier could still need a weaker code. In the union frontier
                    # that point cannot survive. Only use exact late-frontier queries.
                    if kind != "early" and covers(late, v) and v not in at[i]:
                        raise ValueError("missing late")
                    if kind != "arrival":
                        block = requirement(fixed, F[i], v)
                        if block is not None:
                            rules.add(block)
                    if not rules:
                        raise ValueError("no path")
                    tasks[kind].append((name, i, v, tuple(sorted(rules))))
        print(name, counts, flush=True)
        report[name] = dict(counts=counts, witnesses=samples)
    encoders = {}
    lookup = {k: (G, F) for k, G, F, T in data}
    for kind, rows in tasks.items():
        clauses = sorted(set(row[3] for row in rows))
        for n in range(1, 33):
            c, _ = search(clauses, n)
            if c is not None:
                break
        if c is None:
            raise ValueError("no encoder")
        use = Counter()
        for name, i, v, _ in rows:
            G, F = lookup[name]
            a = kind != "arrival" and test_early(G, F, i, v, c)
            b = kind != "early" and any(verify(G, F, j, v, c) for j in G[i] | {i})
            if not a and not b:
                raise ValueError("no decoding")
            use["either" if a and b else "early" if a else "arrival"] += 1
        encoders[kind] = dict(
            size=n, code=c, replay=use, total=len(rows), constraints=len(clauses)
        )
        print(kind, n, len(rows), use, flush=True)
    put(ROOT / "when.json", dict(panels=report, codes=encoders))


if __name__ == "__main__":
    run(Path(sys.argv[1]))
