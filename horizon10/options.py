"""Induce attainable joint score vectors and witness programs from transition receipts.
No utility scalarization is used to generate or prune these programs.
"""

from .exchanges import *
import json
from itertools import product
from collections import Counter


def front(rows):
    # A coordinate is a possible scoring law. Keep all incomparable continuations.
    rows = sorted(set(rows), reverse=True)
    if len(rows[0]) == 2:
        b = None
        for x, y in rows:
            if b is None or y > b:
                yield (x, y)
                b = y
        return
    keep = []
    for v in rows:
        if not any(all(a >= b for a, b in zip(w, v)) for w in keep):
            keep.append(v)
            yield v


def laws(F):
    names = {}
    for k, x in enumerate(F):
        names.setdefault(x, []).append(k)
    return list(names.values())


def joins(continuations, obs):
    # Learn a dispatch table for each observable class. Recombine alternatives
    # independently only when execution could distinguish the observations.
    groups = laws(obs)
    opts = []
    for mask in groups:
        projected = {}
        for v in continuations:
            projected[tuple(v[k] for k in mask)] = v
        opts.append([(key, projected[key]) for key in front(projected)])
    for parts in product(*opts):
        joint = [None] * len(obs)
        traces = []
        for mask, (frag, v) in zip(groups, parts):
            for k, x in zip(mask, frag):
                joint[k] = x
            traces.append((obs[mask[0]], continuations[v]))
        yield tuple(joint), traces


def advance(G, F, last, observe):
    out = []
    for i, edges in enumerate(G):
        options = {}
        for j in sorted(edges | {i}):
            for v, branches in (
                joins(last[j], F[j])
                if observe
                else ((z, [(0, q)]) for z, q in last[j].items())
            ):
                options.setdefault(v, (j, branches))
        out.append({v: options[v] for v in front(options)})
    return out


def get_score(policy, states, world, observable, G, i):
    if policy is None:
        return states[i][world]
    j, branches = policy
    if j != i and j not in G[i]:
        raise ValueError("illegal")
    y = states[j][world] if observable else 0
    return get_score(dict(branches)[y], states, world, observable, G, j)


def depth(row):
    p = list(row)
    ideal = list(map(max, zip(*p)))
    return min(max(a - b for a, b in zip(ideal, v)) for v in p)


def covers(row, v):
    return any(all(a >= b for a, b in zip(x, v)) for x in row)


def inspect_pair(V, A, B, r=3):
    G = graph(len(V), fibers(V, r))
    F = list(zip(A, B))
    # The first step can reveal the world, but has no further action on its own.
    first = advance(G, F, [{v: None} for v in F], False)
    result = Counter()
    examples = {}
    totals = Counter()
    # An exact two-turn implementation using the same composition law, restricted
    # to tied starts. Terminal observation has no bearing on the last turn.
    for i, (u, v) in enumerate(F):
        if u != v:
            continue
        star = G[i] | {i}
        plain = {}
        choices = {}
        for j in sorted(star):
            for p, tail in first[j].items():
                plain.setdefault(p, (j, [(0, tail)]))
            for p, children in joins(first[j], F[j]):
                choices.setdefault(p, (j, children))
        L = list(front(plain))
        R = list(front(choices))
        gap, gain = depth(L), depth(L) - depth(R)
        if not all(covers(R, v) for v in L):
            raise ValueError("lost choices")
        if list(map(max, zip(*L))) != list(map(max, zip(*R))):
            raise ValueError("inconsistent")
        new = [p for p in R if not covers(L, p)]
        for p in new:
            head, d = choices[p]
            for k in range(len(p)):
                child = dict(d)[F[head][k]]
                if get_score(child, F, k, False, G, head) != p[k] or head not in star:
                    raise ValueError("false witness")
        # Reverse check with threshold tests without skyline pruning.
        if gap:
            targets = [max(x) for x in zip(*L)]
            nodes = interval(G, star)
            if set(front(F[j] for j in nodes)) != set(L):
                raise ValueError("direct endpoints")
            rects = set(L)
            for j in star:
                if F[j][0] != F[j][1]:
                    rects.add(tuple(max(F[k][a] for k in G[j] | {j}) for a in [0, 1]))
            if set(front(rects)) != set(R):
                raise ValueError("direct policy")
        tag = "reduced" if gain else ("expanded" if new else "unchanged")
        result[str((bool(gap), tag))] += 1
        totals["compared"] += 1
        totals["new_skyline"] += len(new)
        if gap:
            totals["old_conflicts"] += 1
            totals["fresh_goals"] += sum(
                max(y for x, y in R if x >= s) - max(y for x, y in L if x >= s)
                for s in range(
                    min(min(x for x, y in L), min(x for x, y in R)),
                    max(x for x, y in L) + 1,
                )
            )
        if new and (gap, tag) not in examples:
            p = new[0]
            examples[gap, tag] = dict(
                start=i, old=L, after=R, target=p, tree=choices[p]
            )
    return dict(
        census=result, counts=totals, examples={str(k): v for k, v in examples.items()}
    )


def interval(G, star):
    return star.union(*(G[j] for j in star))


def run(path):
    a, b, _ = seed(path)
    z = bundles(a)
    book = {}
    for k, t in json.loads((ROOT / "transport.json").read_bytes()).items():
        i, j = int(k), t["twin"]
        if i >= j:
            continue
        V, A = states(z[i], b)
        W, B = states(z[j], b)
        if V != W:
            raise ValueError("support")
        book[k] = inspect_pair(V, A, B)
        print(k, book[k]["census"], book[k]["counts"], flush=True)
    put(ROOT / "options.json", book)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
