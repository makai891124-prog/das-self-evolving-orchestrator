"""A second development round consumes only the first two external receipts."""

import sys, json, hashlib
from pathlib import Path
from .boundary.lab import SYSTEM
from .boundary.ledger import HERE, read, put
from .summit.program import parse, run


def check(code):
    f = parse(code, "rate")
    vectors = [
        [0] * 6,
        [10] * 6,
        [-3] * 6,
        [1] * 11 + [-80],
        [100] + [-4] * 11,
        [8, 8, 7, 6, 9, -1],
        [4, 4, 4, 4, 0, 0],
    ]
    results = [run(f, a) for a in vectors]
    if any(type(v) != int for v in results):
        raise ValueError("integer required")
    z, w, l, loss, lucky, stable, mixed = results
    tests = [z == 0, w > 0, l < 0, loss < 0, lucky <= 0, stable > 0, mixed > 0]
    for v, y in zip(vectors, results):
        tests.append(y == run(f, v[::-1]))
        tests.append(y == run(f, v + v))
    return sum(tests), dict(
        score=sum(tests),
        maximum=len(tests),
        flat_success_harm_netLoss_outlier_stable_zeroTies=results,
    )


def evolve(fresh=None):
    gains = {}
    for tag in ("small", "large"):
        r = read(HERE / (tag + ".json"))["tests"]
        gains[tag] = {
            k: r[k]["domains"]
            for k in ("on-off", "off-field4", "on-on_swap", "adaptive-equal")
        }
    arc = {} if fresh else read(HERE / "rates.json")
    if fresh:
        from orchestrator.adapt_history import local_request

        fresh.mkdir(parents=True, exist_ok=True)
    past = []
    for i in range(8):
        old = str(max(past, key=lambda a: a[0])) if i % 2 and past else ""
        detail = (
            ("Observed signed gains per domain: " + str(gains)) if i % 3 == 0 else ""
        )
        prompt = (
            "Write def rate(g): return one integer confidence score for using a specialist instead of the incumbent policy. g is a list of 4 to 26 paired terminal loss reductions, signed integers. Higher score means more support. Require a positive score for stable gains, negative for net harm. A single lucky win amidst many losses should not pass. All ties score zero. Be independent of input order and duplicating the entire list. Propose your own statistic. "
            + detail
            + "\nPrevious tests: "
            + old[:700]
            + "\nOne concise function only. Integer division //."
        )
        spec = dict(
            system=SYSTEM,
            prompt=prompt,
            seed=27870 + 17 * i,
            temperature=0.12 + 0.09 * i,
            cap=260,
        )
        digest = hashlib.sha256(json.dumps(spec, sort_keys=True).encode()).hexdigest()
        key = str(i)
        if fresh:
            p = fresh / ("rate" + key + ".json")
            src = local_request(
                p, SYSTEM, prompt, spec["seed"], 260, spec["temperature"]
            ).replace("\r", "")
            arc[key] = dict(text=src, digest=digest, utc=read(p)["utc"])
        if arc[key]["digest"] != digest:
            raise ValueError("feedback mismatch")
        src = arc[key]["text"]
        try:
            score, detail = check(src)
        except Exception as e:
            score, detail = -1, type(e).__name__ + ":" + str(e)[:80]
        past.append([score, detail, src])
        if fresh:
            (fresh / "progress.json").write_text(json.dumps(past))
            print(i, score, flush=True)
    if fresh:
        put(fresh / "rates.json", arc)
    return past


if __name__ == "__main__":
    v = evolve(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
    print(max(v, key=lambda x: x[0]))
