"""Trace what a compressed history can still do after expanding its reserve."""

from functools import cache
from itertools import product
import json
from .memory45 import TRIALS
from .notice43 import ROOT, ids, mask, atoms


def powerset(bits):
    s = bits
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & bits


def split(items, key):
    d = {}
    for j in items:
        d.setdefault(key(j), []).append(j)
    return tuple(tuple(v) for v in d.values())


def letter(j):
    _, a, b, _ = TRIALS[j]
    return 2 * a + b


def partition_codes():
    # One representative for every partition of four possible histories.
    for v in product(range(4), repeat=4):
        if all(v[i] <= 1 + max(v[:i], default=-1) for i in range(4)):
            yield v


@cache
def compress(options):
    # options[j] is a bit mask of insertions for *the observable cell*
    # of trial j. Even with full memory, M0 and L4 share their observation.
    def groups(code):
        return split(range(9), lambda j: (code[letter(j)], TRIALS[j][-1]))

    def one(cell):
        result = options[cell[0]]
        for j in cell[1:]:
            result &= options[j]
        return bool(result)

    def all_actions(cell):
        return len({options[j] for j in cell}) == 1

    values = []
    for goal in (one, all_actions):

        @cache
        def cost(cell):
            if goal(cell):
                return 0
            children = [split(cell, lambda j: TRIALS[j][i]) for i in (1, 2)]
            return len(cell) + min(
                sum(cost(g) for g in parts) for parts in children if len(parts) > 1
            )

        feasible = [v for v in partition_codes() if all(map(goal, groups(v)))]
        charges = [
            sum(cost(g) for g in groups(tuple((b >> i) & 1 for i in range(4))))
            for b in range(16)
        ]
        values.append(
            dict(
                labels=min(max(v) + 1 for v in feasible),
                partitions=["".join(map(str, v)) for v in feasible],
                cost=charges,
            )
        )
    return dict(one=values[0], all=values[1])


def coverage(A, L, D):
    # A: strict fourth then zero-read fifth with at most one cancellation.
    # L: strict fourth followed by one read without cancellation.
    # D: M3 with a three-read fourth and no cancellation.
    if not (D and A & L):
        return None
    return tuple(
        D if i == 4 else A if g == "E" else L if i == 5 else A & L
        for i, (g, *_) in enumerate(TRIALS)
    )


def observations(start, t, levels, final, paths):
    M = [m for m in levels[4] if not t & ~m]
    ends = [e for e in levels[5] if not start & ~e]
    strict = [(m, e) for m in M for e in ends if (m & ~e).bit_count() <= 1]
    latest = [(m, e) for m, e in strict if not t & ~e]
    late = [(m, e) for m in M for e in final if not m & ~e]
    mid = [(mask(m), mask(e)) for p, m, e in paths if t == mask(p)]
    u = t
    for m, e in strict + late + mid:
        u |= m | e

    def view(pool, witnesses):
        actions = 0
        for m, e in witnesses:
            if not (m | e) & ~pool:
                actions |= m ^ t
        return actions

    valid = {}
    for bits in powerset(u ^ t):
        a, l, d = [view(bits | t, p) for p in (strict, late, mid)]
        if coverage(a, l, d):
            assert a == view(bits | t, latest)
            valid[bits] = (a, l, d)
    # Remove an ID only if toggling it changes no feasible result anywhere.
    active = sum(
        b for b in atoms(u ^ t) if any(valid.get(x ^ b) != v for x, v in valid.items())
    )
    projected = {k: v for k, v in valid.items() if not k & ~active}
    assert all(valid.get(k) == projected.get(k & active) for k in powerset(u ^ t))
    return active, (u ^ t) ^ active, projected


def pack(bits, keys):
    assert not bits & ~sum(keys)
    return sum(1 << i for i, b in enumerate(keys) if b & bits)


def describe(entries, active, idle, t, profiles):
    keys = [1 << i for i in ids(active)]
    data = []
    chains = {}
    for k, (a, l, d) in sorted(
        profiles.items(), key=lambda x: (x[0].bit_count(), x[0])
    ):
        current = coverage(a, l, d)
        info = compress(current)
        state = str(info["all"]["labels"])
        assert entries.setdefault(state, info) == info
        # A known request has priority if feasible. Otherwise deployment
        # still needs an ordinary legal insertion, even on a negative reply.
        critical = 0
        for request in powerset(active):
            preferred = tuple((request & s) or s for s in current)
            offer = compress(preferred)["one"]
            assert offer == info["one"] or offer == info["all"]
            critical += offer["labels"] == 3
        data.append([*(pack(v, keys) for v in (k, a, l, d)), int(state), critical])
        cand = [(0, [k])]
        for b in atoms(k):
            if k ^ b in chains:
                n, path = chains[k ^ b]
                prev = compress(coverage(*profiles[k ^ b]))["all"]["labels"]
                cand.append((n + int(prev != int(state)), path + [k]))
        chains[k] = min(cand, key=lambda p: (-p[0], len(p[1]), p[1]))
    n, path = min(chains.values(), key=lambda p: (-p[0], len(p[1]), p[1]))
    return dict(
        core=ids(t),
        index=ids(active),
        projected_out=ids(idle),
        changes=n,
        chain=[ids(t | v) for v in path],
        profiles=sorted(data),
    )


def main():
    old = json.loads((ROOT / "catalog42.json").read_bytes())
    prior = json.loads((ROOT / "notice43.json").read_bytes())
    entries = {}
    panels = {}
    for name in ("334", "336", "341"):
        lev = {int(k): list(map(mask, v)) for k, v in old[name]["catalogues"].items()}
        final = list(map(mask, prior[name]["one_read"]))
        seen = None
        starts = []
        for row in prior[name]["starts"]:
            if row["fixed"]["support"] != 6:
                continue
            starts.append(row["initial"])
            (t,) = {mask(p) for p, _, _ in row["paths"][2]}
            result = observations(mask(row["initial"]), t, lev, final, row["paths"][1])
            panel = describe(entries, result[0], result[1], t, result[2])
            if seen is not None:
                assert panel == seen
            seen = panel
        panels[name] = dict(starts=starts, **seen)
        print(name, len(seen["profiles"]), seen["changes"], seen["chain"], flush=True)
    a, b = [entries[s]["all"]["cost"] for s in ("2", "3")]
    regrets = [max(x - min(a), y - min(b)) for x, y in zip(a, b)]
    compact = dict(
        panels=panels,
        memory=entries,
        minimax=dict(
            regret=min(regrets),
            codes=[i for i, v in enumerate(regrets) if v == min(regrets)],
        ),
    )
    print("costs", a, b, "minimax", compact["minimax"])
    path = ROOT / "merge46.json"
    if path.exists():
        assert compact == json.loads(path.read_bytes())
    else:
        path.write_text(json.dumps(compact, indent=1) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
