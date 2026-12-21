"""Stagnation recovery. Infer list structure and replace failed prompts with compact executable cases."""

from .lab import (
    runlab,
    TASKS,
    SYSTEM,
    read,
    put,
    HERE,
    parse,
    run,
    evaluate,
    capture,
    hashlib,
    json,
    sys,
    Path,
)


def describe(obj):
    if isinstance(obj, list):
        return "list(" + str(len(obj)) + ", " + describe(obj[0]) + ")"
    return type(obj).__name__


def inspect_cases(k, record):
    x, y, q, _ = record
    prototypes = {
        "sense": dict(x=x, y=y, q=q[0]),
        "bid": dict(y=y),
        "cost": dict(r=[980 - 42 * i for i in range(15)]),
        "falsify": dict(y=[4, 7, 2, 3]),
        "judge": dict(a=[1, 1], b=[1, 1], c=[7, 8], d=[8, 8]),
    }
    proto = prototypes[k]
    name = "def " + k + "(" + ",".join(proto) + "):"
    return (
        name
        + "\n"
        + str({a: describe(b) for a, b in proto.items()})
        + ". Example inputs: "
        + str(proto)
        + ". Sizes vary."
    )


def remedy(folder, fresh=None):
    history = runlab(folder, fresh)
    data = capture(folder)
    if fresh is not None:
        from orchestrator.adapt_history import local_request
    archive = {} if fresh else read(HERE / "repair.json")
    for i in range(6):
        for j, k in enumerate(["falsify", "cost", "bid", "judge", "sense"]):
            old = history[k]
            best = max(old, key=lambda r: r[0])
            if k in ("judge", "cost") and best[0] == {"judge": 24, "cost": 12}[k]:
                continue
            if k == "falsify" and best[0] >= 150:
                continue
            sig = inspect_cases(k, data[i % 4])
            failure = old[-1][1]
            extra = ""
            if type(failure) == dict and failure.get("first_failure"):
                extra = " Failed a,b,c,d,expected: " + str(failure["first_failure"][0])
            msg = sig + "\n" + TASKS[k] + "\n" + extra
            if i % 2 == 1:
                msg += "\nLatest test: " + str(failure)[:210]
            if i > 1 and best[0] > 0:
                msg += "\nFind another solution, earlier one: " + best[2][:250]
            msg += "\nOnly the function, integer arithmetic. Match signature exactly."
            params = dict(
                system=SYSTEM,
                prompt=msg,
                seed=187709 + 11 * i + j,
                cap=290,
                temperature=0.19 + 0.12 * i,
            )
            digest = hashlib.sha256(
                json.dumps(params, sort_keys=True).encode()
            ).hexdigest()
            key = k + str(7 + i)
            if fresh:
                p = fresh / (key + ".json")
                src = local_request(
                    p, SYSTEM, msg, params["seed"], 290, params["temperature"]
                ).replace("\r", "")
                archive[key] = dict(digest=digest, utc=read(p)["utc"], text=src)
            if archive[key]["digest"] != digest:
                raise ValueError("feedback divergence " + key)
            src = archive[key]["text"]
            try:
                score, diag = evaluate(k, src, data)
            except Exception as ex:
                score, diag = -1, type(ex).__name__ + ":" + str(ex)[:80]
            old.append([score, diag, src[:550]])
            if fresh:
                (fresh / "after.json").write_text(json.dumps(history))
                print(key, score, flush=True)
    if fresh:
        put(fresh / "repair.json", archive)
    return history


if __name__ == "__main__":
    h = remedy(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
    for k, v in h.items():
        print(k, [row[0] for row in v])
