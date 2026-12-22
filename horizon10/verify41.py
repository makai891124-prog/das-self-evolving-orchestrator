"""Independent verification via families of leaf obligations and concrete question trees."""

from .outage import *


def plans(F, data, i, d):
    one, two, goal, q, levels = data[i]
    full = (1 << len(goal)) - 1
    covering = []
    for j, target in enumerate(goal):
        covering.append(sum(1 << t for t in two if F[t][j] >= target))
    existing = sum(1 << t for t in one)
    splits = {
        sum((value <= c) << j for j, value in enumerate(F[t])) for t in q for c in F[t]
    }

    @lru_cache(None)
    def go(S, h):
        common = -1
        for j in range(len(goal)):
            if (S >> j) & 1:
                common &= covering[j]
        if common & existing:
            return [()]
        options = set()
        if common.bit_count() >= 2:
            options.add((common,))
        if h:
            # A conjunction of two subtrees needs the union of their outstanding obligations.
            for m in {S & x for x in splits} - {0, S}:
                for a in go(m, h - 1):
                    for b in go(S ^ m, h - 1):
                        u = set(a + b)
                        keep = tuple(
                            sorted(
                                t
                                for t in u
                                if not any(r != t and r & t == r for r in u)
                            )
                        )
                        if not keep:
                            return [()]
                        options.add(keep)
        # Drop a plan only if a weaker set of requirements already suffices.
        out = []
        for p in sorted(
            options, key=lambda a: (len(a), -sum(t.bit_count() for t in a), a)
        ):
            if not any(
                all(any(s & t == s for s in p) for t in earlier) for earlier in out
            ):
                out.append(p)
        return out

    return go(full, d)


def reject(F, data, record):
    # Every unresolved start gives a mandatory set of additions. For each viable plan
    # choose its narrowest outstanding leaf, then union over those alternative plans.
    domains = [plans(F, data, i, record["d"]) for i in record["unsat"]]
    calls = Counter()

    def search(chosen, k, forbidden):
        calls[k] += 1
        bound = None
        for family in domains:
            need = 0
            for plan in family:
                subset = None
                for requirement in plan:
                    missing = 2 - (requirement & chosen).bit_count()
                    if missing <= 0:
                        continue
                    allowed = requirement & ~(chosen | forbidden)
                    if missing > k or allowed.bit_count() < missing:
                        break
                    if subset is None or allowed.bit_count() < subset.bit_count():
                        subset = allowed
                else:
                    if subset is None:
                        need = None
                        break
                    need |= subset
            if need is None:
                continue
            if not need:
                return False
            if bound is None or need.bit_count() < bound.bit_count():
                bound = need
        if bound is None:
            return True
        for z in atoms(bound):
            if search(chosen | z, k - 1, forbidden):
                return True
            forbidden |= z
        return False

    assert not search(0, record["slots_limit"], 0)
    return dict(nodes=sum(calls.values()), plans=[len(x) for x in domains])


def certify(F, data, record):
    slots = record["slots"]
    assert len(set(slots)) == len(slots) == record["slots_limit"]
    result = {}
    for i, (one, two, goal, q, _) in data.items():
        pairs = list(combinations(sorted(set(slots) & two), 2))
        virtual = [tuple(map(min, zip(F[x], F[y]))) for x, y in pairs]
        policy = tree(
            F + virtual,
            goal,
            q,
            one | set(range(len(F), len(F) + len(pairs))),
            False,
            record["d"],
        )
        assert policy
        for j, g in enumerate(goal):
            v = policy["policy"]
            while isinstance(v, list):
                t, c, x, y = v
                assert t in q
                v = x if F[t][j] <= c else y
            for lost in slots:
                pick = (
                    v if v < len(F) else next(t for t in pairs[v - len(F)] if t != lost)
                )
                assert pick in one or (pick in slots and pick != lost and pick in two)
                assert F[pick][j] >= g
        result[i] = dict(pairs=pairs, tree=policy["policy"])
    return result


if __name__ == "__main__":
    a, b = normalized()
    Z = bundles(a)
    for name in (334, 336, 341):
        F, data, _ = setup40(name, Z, b)
        rows = json.loads((ROOT / f"exchange{name}.json").read_bytes())
        output = {}
        for entry in rows:
            k = entry["slots_limit"]
            d = entry["d"]
            if "slots" in entry:
                answer = certify(F, data, entry)
                print(name, k, d, "certified", len(answer), flush=True)
            else:
                answer = reject(F, data, entry)
                print(name, k, d, answer, flush=True)
            output[f"{k}_{d}"] = answer
        put(ROOT / f"verify41_{name}.json", output)
