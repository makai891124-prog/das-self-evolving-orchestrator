"""Reconstruct the previous 158 changes with the same paid prefixes and source states."""

from ..retention_transfer import *
from .. import retention_transfer as prev
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from unittest.mock import patch

HOME = Path(__file__).resolve().parent


def preserved():
    if seal() != read(ROOT29 / "freeze.json") or locks() != read(ROOT29 / "lock2.json"):
        raise ValueError("ancestor changed")


def repeat():
    preserved()
    p = read(ROOT29 / "choice.json")["selected"]
    fixed = read(ROOT29 / "revision.json")["chosen"]
    prev.RULE = certify(p)
    keys = defaultdict(Counter)
    blocks = defaultdict(Counter)
    info = Counter()
    for off, rev in product([False, True], repeat=2):
        last = None
        for day in range(3):
            b = Batch(list(extra(off, rev, day)))
            plain, st = b.play(p, continuation=True)
            if day:
                keys["natural"].update(delta(b.play(p, seed=last), plain))
                with patch.object(cells, "start", ordered):
                    cold = b.play(p, record=True)
                    full = b.play(p, seed=last)
                    arms = {}
                    for i in range(2):
                        removed = list(last)
                        removed[i] = np.zeros_like(removed[i])
                        arms["erase" + str(i)] = b.play(p, seed=removed)
                    for k, step in [("other_seed", 1), ("other_family", 4)]:
                        idx = [
                            (
                                (j // 4) * 4 + (j + step) % 4
                                if step == 1
                                else (j + step) % len(cold)
                            )
                            for j in range(len(cold))
                        ]
                        arms[k] = b.play(p, seed=tuple(x[idx] for x in last))
                    arms["sign"] = b.play(
                        p, seed=tuple(np.sign(x) * 1000 for x in last)
                    )
                    arms["counter_only"] = b.play(p, counter=18)
                    for k, v in arms.items():
                        keys["full_vs_" + k].update(delta(full, v))
                    keys["fixed"].update(delta(b.play(fixed, seed=last), b.play(fixed)))
                    keys["stress"].update(delta(full, cold))
                    keys["same" if day == 1 else "other"].update(delta(full, cold))
                    for j, (a, v) in enumerate(zip(full, cold)):
                        guard = v["prefix"][0] > int(last[1][j, 0])
                        group = str((guard, v["prefix"][0] > 0))
                        blocks[group].update(delta([a], [v]))
                        if a["path"] != v["path"]:
                            info.update(changed=1)
                            for k, z in arms.items():
                                if z[j]["path"] == v["path"]:
                                    info["cancel_" + k] += 1
                                if z[j]["path"] == a["path"]:
                                    info["kept_" + k] += 1
            last = st
    if keys["stress"]["path"] != 158 or keys["natural"]["path"] != 0:
        raise ValueError("not reproduced")
    print(dict(keys), dict(blocks), info)
    put(HOME / "origin.json", dict(actions=keys, guard=blocks, changed_only=info))


if __name__ == "__main__":
    repeat()
