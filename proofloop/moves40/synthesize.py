"""Build the smallest program bank spanning different learned edits and controller roles."""

from .timecode import *


def score40(z):
    c = z["summary"]
    return c["local"], c["old"], c["win_new"], c["direct"], -c.get("fallback", 0)


def assemble():
    suite = list(sample40())
    sources = read(HOME40 / "sources.json")
    clocks = [
        ast.unparse(decode(v["text"], "clock"))
        for k, v in sources.items()
        if k.startswith("clock") and "error" not in read(HOME40 / "feedback.json")[k]
    ]
    faults = {
        k: challenges(v["text"])
        for k, v in sources.items()
        if k.startswith("challenge")
        and "error" not in read(HOME40 / "feedback.json")[k]
    }
    pool = {}

    def candidates(name):
        for k, v in read(HOME40 / (name + ".json")).items():
            if "trace" in v:
                pool[k] = dict(
                    code=dict(left=[v["src"]], hold=bool(v.get("hold"))), **v
                )

    for name in ("pool", "integrated", "paths"):
        candidates(name)

    def top(keys):
        return max(keys, key=lambda k: score40(pool[k]))

    address = top(k for k in pool if k.startswith("index"))
    plain = top(k for k in pool if k.startswith(("new", "op")))
    timed = top(k for k in pool if k.startswith("path"))
    dense = max(
        (k for k in pool if k not in (address, timed)),
        key=lambda k: (pool[k]["domains"]["bbob"], score40(pool[k])),
    )
    # Use more than one edit per query if a learned sequence or a composition can do so.
    codes = {}
    for key in [timed, address, plain, dense]:
        codes[key] = pool[key]["code"]
    for k in pool:
        if k.startswith("path"):
            codes[k] = pool[k]["code"]
    letters = list(dict.fromkeys([pool[x]["src"] for x in (address, timed, dense)]))
    for j, (x, y) in enumerate(product(letters, repeat=2)):
        codes["word" + str(j)] = dict(left=[x, y], hold=x == pool[timed]["src"])
    for j, fn in enumerate(clocks):
        for swap in (0, 1):
            left = pool[timed]["src"]
            right = pool[address]["src"]
            codes["when" + str(j) + "_" + str(swap)] = dict(
                left=[left],
                right=[left, right] if swap else [right],
                clock=fn,
                hold=True,
            )
    stats = {}
    for name, code in codes.items():
        stats[name] = (
            pool[name] if name in pool else dict(code=code, **assess(code, suite))
        )
    winner = (
        top(k for k in pool if k.startswith("path") and k != timed)
        if sum(k.startswith("path") for k in pool) > 1
        else address
    )

    def best(prefix):
        return max(
            (k for k in stats if k.startswith(prefix)), key=lambda k: score40(stats[k])
        )

    selected = []
    cross = max(
        (
            k
            for k, c in codes.items()
            if k.startswith("word")
            and len(set(c["left"])) == 2
            and set(c["left"]) == {pool[address]["src"], pool[timed]["src"]}
        ),
        key=lambda k: score40(stats[k]),
    )
    for k in [timed, dense, winner, best("when"), best("word"), address, cross]:
        if stats[k]["trace"] not in [stats[m]["trace"] for m in selected]:
            selected.append(k)
    # Test actual syntax on model-generated hostile inputs. Search for a minimal distinguishing suite.
    names = list(dict.fromkeys([plain, *selected]))
    signatures = []
    cases = []
    for key, tests in faults.items():
        for idx, ((b, u, v, r), t) in enumerate(tests):
            hist = tuple(
                (j, tuple(x / 200 for x in z)) for j, z in enumerate((b, u, v))
            )
            values = [apply40(codes[k], hist, r, t, "bits") for k in names]
            cases.append((key, idx))
            signatures.append(values)
    unresolved = set(combinations(range(len(names)), 2))
    initial = len(unresolved)
    residual = []
    while unresolved:
        gain = lambda idx: [
            (i, j)
            for i, j in sorted(unresolved)
            if signatures[idx][i] != signatures[idx][j]
        ]
        idx = max(range(len(cases)), key=lambda a: len(gain(a)))
        found = gain(idx)
        if not found:
            break
        residual.append(dict(case=cases[idx], separated=found))
        unresolved.difference_update(found)
    print("Selected", selected, "raw", plain, "indices", address, flush=True)
    for n in selected:
        print(n, stats[n]["summary"], flush=True)
    put(
        HOME40 / "selection.json",
        dict(
            candidates=stats,
            order=selected,
            raw=plain,
            index=address,
            stress=dict(
                order=names,
                generated=len(cases),
                pairs=initial,
                reduced=residual,
                unresolved=sorted(unresolved),
            ),
        ),
    )


def vocab():
    d = read(HOME40 / "selection.json")
    return [d["candidates"][k]["code"] for k in d["order"]]


if __name__ == "__main__":
    assemble()
