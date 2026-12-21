"""Mine contradictions of the selected rule and ask the local reviewer for revisions."""

from .learn import HERE, read, put, prior, gain, veto, compiled, run, Path, sys
from .propose import SYSTEM, json, sha256


def mine(book, stage):
    problems = set()
    for p in stage["experiments"]:
        for ctrl in p["controls"]:
            g = gain(book, p["plan"], ctrl)
            if not veto(stage["rules"]["veto"], g) and sum(g) <= 0:
                problems.add(tuple(g))
    return sorted(problems)


def judge(src, g):
    r = run(compiled(src, "reject"), g)
    if type(r) != bool:
        raise TypeError("need boolean")
    return r


def evaluate(src, book, stage, problems):
    cases = [([0] * 5, True), ([7] * 9, False), ([-1] * 4, True)] + [
        (list(x), True) for x in problems
    ]
    out = {}
    for g, target in cases:
        if judge(src, g) != target:
            return dict(error="reject(" + str(g) + ") should be " + str(target))
    for p in stage["experiments"]:
        for ctrl in p["controls"]:
            g = gain(book, p["plan"], ctrl)
            for j, y in enumerate(g):
                x = g[:j] + g[j + 1 :]
                reject = judge(src, x)
                if reject != judge(src, x[::-1]) or reject != judge(
                    src, [2 * z for z in x]
                ):
                    return dict(error="changed under order or unit conversion")
                if not reject and (sum(x) <= 0 or not judge(src, [-z for z in x])):
                    return dict(error="inconsistent endorsement on " + str(x))
                out[tuple(g), j] = 0 if reject else (1 if y > 0 else -1)
    return dict(
        correct=sum(z > 0 for z in out.values()),
        wrong=sum(z < 0 for z in out.values()),
        defer=sum(z == 0 for z in out.values()),
        score=sum(out.values()),
    )


def revise(folder, output=None):
    if output:
        from orchestrator.adapt_history import local_request

        output.mkdir(exist_ok=True, parents=True)
    book, _ = prior(folder)
    stage = read(HERE / "trained.json")["stages"][-1]
    bad = mine(book, stage)
    raw = {} if output else read(HERE / "review.json")
    lib = []
    for i in range(6):
        prev = str(lib[-1])[:390] if lib else "No alternative yet."
        prompt = (
            "Design def reject(g): for signed gains across different domains. Return a boolean True to withdraw a transfer claim, False to keep. Positive values are improvements. The current policy accepts a win majority. Here it accepted a costly reversal: "
            + str(bad[i % len(bad)])
            + ". A replay showed a collective loss of "
            + str(-sum(bad[i % len(bad)]))
            + ". Repair the criterion. Avoid arbitrary thresholds in units. A uniform gain should pass. No change is not progress. Choose your own logic for mixed gains.\nLast test: "
            + prev
            + "\nOnly Python code."
        )
        key = str(i)
        args = (SYSTEM, prompt, 182888 + i, 225, 0.16 + 0.12 * i)
        digest = sha256(json.dumps(args).encode()).hexdigest()
        if output:
            path = output / (key + ".json")
            text = local_request(path, *args).replace("\r", "")
            raw[key] = dict(text=text, sha=digest, utc=read(path)["utc"])
        if raw[key]["sha"] != digest:
            raise ValueError("review drift")
        text = raw[key]["text"]
        try:
            r = evaluate(text, book, stage, bad)
        except Exception as e:
            r = {"error": type(e).__name__}
        lib.append(dict(test=r, text=text))
        if output:
            print(key, r, flush=True)
    if output:
        put(output / "review.json", raw)
    pool = [v for v in lib if "score" in v["test"]]
    best = max(pool, key=lambda v: v["test"]["score"]) if pool else None
    return dict(witnesses=bad, proposals=lib, selected=best)


if __name__ == "__main__":
    output = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    r = revise(Path(sys.argv[1]), output)
    put((output or HERE) / "refuted.json", r)
    print(r["selected"])
