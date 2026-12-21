"""Reconstruct both futures. Split algorithms see only one paid history at a time."""

from ..lifetime_pairs import *
from collections import Counter, defaultdict
from itertools import product
from hashlib import sha256
from functools import lru_cache
from statistics import mean
import re

ROOT31 = Path(__file__).resolve().parent
LABELS = ("forget", "reuse", "verify", "local")
GPU = Path("../local-model-receipts/conditions-v31")


def check_old():
    if keyset() != read(PAIRS / "next_lock.json"):
        raise ValueError("changed v30")


def compare(a, b):
    z = Counter(diff(x, y) for x, y in zip(a, b))
    return [z[1], z[-1]]


def legacy(tag, xy, off):
    for name, b in blocks(tag, xy, off):
        yield name, b


def scenario(f, pre, r, training):
    data = execute30(f, r)
    inputs = (data["X"][:14], data["Y"][:14], pre[0], pre[1])
    old = roll(f, r, pre, ["", 1, 1])
    paid = roll(f, r, pre, ["", 2, 2])
    obj = r[3]
    # Match the common 14 observations, then buy four distinct schedule entries of the local arm.
    paid0, arms = start(obj, r[4], r[5])
    paid0.extend(obj.buy(x) for x in arms[int(r[5])][1:5])
    local = obj.finish(paid0)
    losses = [data["loss"], old["loss"], paid["loss"], local]
    return inputs, losses


@lru_cache(None)
def old_plan():
    return (
        read(PAIRS / "relearned.json")["selected"],
        read(HOME / "policy.json")["selected"],
    )


def baseline(inputs):
    X, Y, u, s = inputs
    trained, old = old_plan()
    judges = tests()
    k = trained["test"]
    v = occurrences({k: judges[k]}, X, Y, [u, s])[k]
    a = 2 * int((v < trained["cut"]) != trained["reverse"])
    name = old[0].split("_")[0]
    b = decide(old, {old[0]: interpret(judges[name], X + [u], Y + [s])})
    return a, b


def panel31(cache):
    check_old()
    past = read(PAIRS / "paired.json")
    xy = tables(cache, MORE, past["sources"])[1]
    f = policies()[0]
    for tag, off in product(("bits", "bbob", "tables"), (False, True)):
        board = past[tag + "_" + str(off)]
        variants = defaultdict(list)
        for label, group in legacy(tag, xy, off):
            prior = execute30(f, group[0])["memory"]
            for state, r in zip(("stable", "shifted"), group[1:]):
                x, v = scenario(f, prior, r, True)
                a, b = baseline(x)
                variants[state].append((v[a], v[0]))
                yield dict(
                    domain=tag,
                    name=label,
                    off=off,
                    world=state,
                    x=x,
                    loss=v,
                    base=a,
                    previous=b,
                )
        for state, results in variants.items():
            if compare(*zip(*results)) != board[state]["new_vs"]["cold"]:
                raise ValueError("prior mismatch")


def rows():
    return read(ROOT31 / "practice.json")["episodes"]


def diagnosis(cache):
    rr = list(panel31(cache))
    counts = defaultdict(Counter)
    for row in rr:
        v = row["loss"]
        k = counts[row["world"]]
        a = row["base"]
        k["paid"] += int(a == 2)
        k["miss"] += int(a != 2 and diff(v[2], v[0]) == 1)
        k["regret"] += int(a == 2 and diff(v[2], v[0]) == -1)
        k["avoid"] += int(a != 2 and diff(v[2], v[0]) == -1)
    f = policies()[0]
    novel = {}
    for k in ("18", "25"):
        tally = Counter()
        for off, rev in product([False, True], repeat=2):
            for r in new("bits", {}, off, rev):
                if r[1] != k:
                    continue
                a = execute30(f, r)
                b = solve("near", r[3], rev, off, r[4])[0]
                tally[diff(a["loss"], b)] += 1
                tally["duplicate"] += a["dup"]
        novel[k] = [tally[1], tally[-1], tally[0], tally["duplicate"]]
    if (
        len(rr) != 448
        or sum(t[0] for t in novel.values()) != 10
        or sum(t[1] for t in novel.values()) != 18
    ):
        raise ValueError("wrong reconstruction")
    put(ROOT31 / "practice.json", dict(episodes=rr, contrast=counts, novel=novel))
    print(counts, novel)


if __name__ == "__main__":
    diagnosis(Path(sys.argv[1]))
