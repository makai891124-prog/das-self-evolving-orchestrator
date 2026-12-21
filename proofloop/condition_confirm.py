"""Second registration uses new seeds, instances and graph topologies.
Every executable model claim is reported. The eligibility flag is an annotation.
"""

from .condition_anchor import *


def seal():
    if sealed() != read(ROOT31 / "freeze.json"):
        raise ValueError("prior seal")
    items = [
        Path(__file__),
        HERE.parent / "condition_scope.py",
        HERE.parent / "condition_anchor.py",
        HERE / "anchor.json",
        HERE / "research.json",
        HERE / "designs.json",
        ROOT31 / "freeze.json",
    ]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in items
    }


def fresh(off):
    for tag, family, dims, start_id in [
        ("bits", FIDS, (36, 100), 71),
        ("bbob", range(1, 25), (9, 13), 81),
        (
            "graphs",
            (
                "krackhardt_kite_graph",
                "desargues_graph",
                "heawood_graph",
                "pappus_graph",
            ),
            range(6),
            0,
        ),
    ]:
        for i, k in enumerate(family):
            for j, d in enumerate(dims):
                seed = 4100000 + 1000 * i + 10 * j
                triple = []
                for z, delta in [(0, 0), (0, 1), (1, 1)]:
                    if tag == "graphs":
                        task = Cut(k, seed + z)
                        n = task.d
                    else:
                        task = (Bits if tag == "bits" else Black)(
                            k, d, start_id + 2 * j + z
                        )
                        n = d
                    triple.append(
                        (
                            tag,
                            str(k),
                            off,
                            task,
                            choices(n, seed + delta, off),
                            bool(j % 2),
                        )
                    )
                yield tag, triple


def confirm():
    if seal() != read(HERE / "seal.json"):
        raise ValueError("seal mismatch")
    claims = read(HERE / "designs.json")
    text = read(HERE / "research.json")
    fs = {
        k: decode(text[k]["text"], "experiment")
        for k, v in claims.items()
        if "error" not in v["result"]
    }
    f = policies()[0]
    plan = read(HERE / "anchor.json")["chosen"]
    res = {}
    for off in (False, True):
        rr = []
        paid = []
        outcomes = defaultdict(list)
        fails = Counter()
        for tag, b in fresh(off):
            prior = execute30(f, b[0])["memory"]
            for state, r in zip(("stable", "shifted"), b[1:]):
                x = prefix(r, prior)
                claim = oriented(plan, x, fs[plan["source"]])
                if (
                    not claim
                    or claim[0] != 2
                    or any(
                        oriented(plan, shift(x, offset), fs[plan["source"]]) != claim
                        for offset in (-300000, 300000)
                    )
                ):
                    raise ValueError("fixed winner or origin check")
                outcomes["repaired"].append(claim)
                for rival in (0, 1, 3):
                    outcomes["same_winner_vs_" + str(rival)].append((claim[0], rival))
                for k, fn in fs.items():
                    try:
                        p = pair(fn, x)
                    except Exception:
                        fails[k] += 1
                        p = ()
                    outcomes[k].append(p)
                a = route(candidate(), x, baseline(x)[0])
                actual, v = scenario(f, prior, r, False)
                if actual != x:
                    raise ValueError("noncausal")
                # If the old memory had to be acquired on purpose, let the
                # two memoryless arms spend that budget on a current restart.
                t = (*r[:4], b[0][4], r[-1])
                cold = execute30(f, t)["loss"]
                task = t[3]
                seen, arms = start(task, t[4], t[5])
                seen.extend(task.buy(p) for p in arms[int(t[5])][1:5])
                local = task.finish(seen)
                current = [*v, v[a]]
                replacement = [min(v[0], cold), v[1], v[2], min(v[3], local), v[a]]
                rr.append(dict(domain=tag, world=state, loss=current))
                paid.append(dict(domain=tag, world=state, loss=replacement))
        for i in range(4):
            outcomes["frozen_vs_" + str(i)] = [(4, i)] * len(rr)
        part = {
            k: dict(
                errors=fails[k], current=report(rr, ps), reallocated=report(paid, ps)
            )
            for k, ps in outcomes.items()
        }
        res[str(off)] = dict(n=len(rr), results=part)
        print(
            off,
            {
                k: (t["current"].get("total"), t["reallocated"].get("total"))
                for k, t in part.items()
            },
            flush=True,
        )
    put(HERE / "results.json", res)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "seal.json", seal())
    elif sys.argv[1] == "confirm":
        confirm()
    else:
        raise ValueError("unknown command")
