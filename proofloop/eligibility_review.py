"""Policy-level meta-replication. First two v18 blocks now count as development."""

import sys, json
from hashlib import sha256
from pathlib import Path
from .eligibility.propose import SYSTEM, HERE, read, put
from .eligibility.learn import compiled, run


def archive():
    snapshots = [read(HERE / (key + ".json")) for key in ("predictions", "r", "p")]
    items = {}
    for e in range(len(snapshots[0]["claims"])):
        c = snapshots[0]["claims"][e]
        for rival, h in c["controls"].items():
            g = h["gain"]
            x = [g[:6], g[6:12], g[12:]] + [
                d["tests"][e]["effects"][rival]["gain"] for d in snapshots[1:]
            ]
            key = tuple(tuple(y) for y in x)
            if key not in items:
                items[key] = [e, rival, x]
    return list(items.values())


def accept(s, x):
    y = run(compiled(s, "predict"), x)
    if type(y) != bool:
        raise TypeError("return bool")
    return y


def score(fn, records):
    good = bad = miss = 0
    for e, r, x in records:
        for i in range(len(x)):
            v = x[:i] + x[i + 1 :]
            keep = fn(v)
            if keep != fn([m[::-1] for m in v]):
                raise ValueError("sensitive to table order")
            if not keep:
                miss += 1
            elif sum(x[i]) > 0:
                good += 1
            else:
                bad += 1
    return [good - bad, good, bad, miss]


def counterexample(records):
    cases = []
    for e, r, x in records:
        forecast = sum(map(sum, x[:3]))
        if forecast > 0 and min(map(sum, x[3:])) <= 0:
            cases.append((forecast - min(map(sum, x[3:])), e, r, [sum(v) for v in x]))
    return sorted(cases, reverse=True)


def evolve(output=None):
    if output:
        from orchestrator.adapt_history import local_request

        output.mkdir(exist_ok=True, parents=True)
    entries = archive()
    failures = counterexample(entries)
    cache = {} if output else read(HERE / "revisions.json")
    runs = []
    for i in range(7):
        last = str(runs[-1])[:460] if runs else ""
        msg = (
            "Write def predict(x): for whether to trust a relative improvement on a new batch. x is a list of 4 to 5 batches, each is a list of six signed integer gains. Positive means better. A prediction is correct if the sum of gains on the next batch is strictly positive. Output True to certify or False to abstain. Score +1 correct certification, -1 failure, 0 abstain. Some aggregate extrapolations from first 3 batches failed on later two, these are their batch totals: "
            + str([r[-1] for r in failures[:4]])
            + ". Design a robust transferable decision criterion. Do not use domain order. Previous test [score, correct, wrong, abstain]: "
            + last
            + ". Only Python function. No imports."
        )
        key = str(i)
        args = SYSTEM, msg, 181891 + i, 240, 0.14 + 0.108 * i
        sig = sha256(json.dumps(args).encode()).hexdigest()
        if output:
            path = output / (key + ".json")
            text = local_request(path, *args).replace("\r", "")
            cache[key] = dict(text=text, sha=sig, utc=read(path)["utc"])
        if cache[key]["sha"] != sig:
            raise ValueError("forecast drift")
        s = cache[key]["text"]
        try:
            if any(
                accept(s, [[v] * 6] * n) != (v > 0) for v in (-1, 0, 1) for n in (4, 5)
            ):
                raise ValueError("fails uniform signed outcomes")
            status = score(lambda x: accept(s, x), entries)
            for e, r, x in entries:
                accept(s, x)
        except Exception as exc:
            status = str(exc)[:90]
        runs.append(dict(status=status, code=s))
        if output:
            print(i, status, flush=True)
    if output:
        put(output / "revisions.json", cache)
    library = {
        str(i): r["code"] for i, r in enumerate(runs) if type(r["status"]) == list
    }
    methods = {
        "pooled": lambda x: sum(map(sum, x)) > 0,
        "vote": lambda x: sum(1 if y > 0 else -1 if y < 0 else 0 for z in x for y in z)
        > 0,
        "last": lambda x: sum(x[-1]) > 0,
        "none": lambda x: False,
    }
    for k, src in library.items():
        methods[k] = lambda x, s=src: accept(s, x)
    # 'last' is strictly descriptive, fold ordering is not chronological prediction.
    scores = {k: score(fn, entries) for k, fn in methods.items()}
    best = max((k for k in methods if k != "last"), key=lambda k: scores[k][0])
    winner = max(library, key=lambda k: scores[k][0]) if library else None
    predictions = [
        dict(row=e, control=r, decisions={k: fn(x) for k, fn in methods.items()})
        for e, r, x in entries
    ]
    return dict(
        cases=failures,
        programs=runs,
        scores=scores,
        selected=best,
        local=winner,
        predictions=predictions,
    )


if __name__ == "__main__":
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    d = evolve(dest)
    put((dest or HERE) / "forecast.json", d)
    print(d["scores"], d["selected"], d["local"])
