"""Turn winning transitions into an empirically chosen programming task."""

from .rebuild import *


def lesson(rows):
    # Observe, never pass a reference query to the actor.
    seen = defaultdict(Counter)
    for name, k, off, task, d, rev in rows:
        if not isinstance(task, Bits):
            continue
        for action in ("original", "near", "far", "chosen", "unconditional", "equal"):
            trace = []
            buy = task.buy

            def logged(x):
                y, z = buy(x)
                trace.append((y, z))
                return y, z

            with patch.object(task, "buy", logged):
                solve(action, task, rev, off, d)
            header = trace[:12]
            for v, q in trace[12:]:
                if v >= min(y for y, x in header):
                    continue
                distance, level = min(
                    (sum(a != b for a, b in zip(q, x)), y) for y, x in header
                )
                rank = sum(y < level for y, x in header) + 1
                seen[action][(distance, rank)] += 1
    combined = Counter()
    for action in seen:
        combined.update(seen[action])
    (dist, rank), n = combined.most_common(1)[0]
    return dict(
        observed=sum(combined.values()),
        mode=n,
        distance=dist,
        rank=rank,
        by_action={
            k: [[list(key), count] for key, count in v.most_common()]
            for k, v in seen.items()
        },
    )


def discover(cache, gpu=None):
    if gpu:
        gpu.mkdir(parents=True, exist_ok=True)
    saved = {} if gpu else read(HOME / "lessons.json")
    rows = train(cache)
    observed = lesson(rows)
    print(observed, flush=True)
    k, r = observed["distance"], observed["rank"]
    refs = references([row[:-1] for row in rows])
    instructions = f"""Infer an online algorithm. Write one Python function def step(x,y,t,m): only. At each time t=0..17, x is the latest list of integer coordinates with entries +1000 or -1000, y is its scalar integer score (larger is better, scores often all negative). State m starts [] and will be replaced with whatever you return. Return (state, proposal) on EVERY call, proposal a list the same length as x. You design state from scratch using only lists and integers up to 6*len(x)+56 entries. No access to older points. The caller evaluates only your proposals at t=13,14,15,16. Aim for four different proposals each differing in exactly {k} coordinate signs from a point with score rank {r} observed so far (rank 1 is the highest score). Winning actions had this structure. Write compact code, under 14 lines. No methods, no imports, no lambdas, no random, no floats. Use list slicing to copy. """
    log = {}
    champions = []
    feedback = ""
    for it in range(3):
        ids = []
        for j, spec in enumerate(
            [
                "Explain your memory design in a single initial inline comment, then implement it.",
                "Use the minimum persistent information possible. Treat ties carefully.",
                "Find a distinct creative solution tolerant of changes in observation order.",
            ]
        ):
            id = f"s{it}{j}"
            txt = request(
                gpu,
                saved,
                id,
                instructions + spec + " " + feedback,
                30800 + it * 10 + j,
                413,
                0.18 + 0.21 * j,
            )
            score = grade(txt, rows, refs)
            log[id] = score
            ids.append(id)
            print(id, score, flush=True)
        eligible = [
            id
            for id, v in log.items()
            if "error" not in v and v["scores"]["bits"][-1] > 0
        ]
        leader = (
            min(
                eligible,
                key=lambda key: (
                    -log[key]["scores"]["bits"][0],
                    -log[key]["scores"]["bits"][-1],
                    -log[key]["average"],
                    log[key]["peak"],
                ),
            )
            if eligible
            else None
        )
        champions.append(leader)
        feedback = (
            "Prior programs (net wins vs near, far, old strategy, new points): "
            + str([{k: v for k, v in log[q].items() if k != "signature"} for q in ids])
        )
        if leader:
            feedback += " Best so far, improve it: " + saved[leader]["text"][:980]
        else:
            feedback += " None could generate an untested binary point. Avoid returning just the last input."
    put(HOME / "lessons.json", saved)
    put(
        HOME / "discovery.json",
        dict(evidence=observed, leaders=champions, candidates=log),
    )


if __name__ == "__main__":
    discover(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
