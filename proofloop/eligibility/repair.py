"""Second generation: search for violations made by the actual previous programs."""

from .propose import (
    HERE,
    SYSTEM,
    ARMS,
    prior,
    read,
    put,
    generate,
    check,
    requests,
    parse,
    run,
    plans,
    sha256,
    Path,
    json,
    sys,
)


def probes(k, s):
    if k == "design":
        return (
            ["valid interventions " + str(plans(s))]
            if plans(s)
            else ["no executable interventions"]
        )
    f = parse(s, k)
    if k == "match":
        a = [4, -1, 3, 5, 18, 18, 2, 5, 1]
        b = [4, -1, 3, 5, 18, 18, 3, 6, 2]
        for x, y, t in [
            (a, b, True),
            (a, b[:5] + [12] + b[6:], False),
            (a[:5] + [12] + a[6:], b[:5] + [12] + b[6:], False),
            (a[:4] + [12, 12] + a[6:], b[:4] + [12, 12] + b[6:], False),
        ] + [(a, b[:i] + [b[i] + 2] + b[i + 1 :], False) for i in range(6)]:
            if bool(run(f, x, y)) != t or bool(run(f, y, x)) != t:
                yield_msg = f"match({x},{y}) should be {t}."
                return [yield_msg]
    if k == "veto":
        for q, v in [
            ([0] * 5, True),
            ([-50] * 5, True),
            ([7] * 5, False),
            ([0, -1, 0, -2, 0], True),
        ]:
            if bool(run(f, q)) != v:
                return ["veto(" + str(q) + ") must give " + str(v)]
    if k == "rival":
        for v in ([1] * 4, [7, 10, 1, 8], [107, 0, 0, 0]):
            if run(f, v) >= run(f, [-z for z in v]):
                return [
                    "A challenger that beats you everywhere is more demanding than one that loses everywhere."
                ]
    return []


def correct(folder, output=None):
    if output:
        from orchestrator.adapt_history import local_request

        output.mkdir(exist_ok=True, parents=True)
    history = generate(folder)
    _, info = prior(folder)
    cache = {} if output else read(HERE / "repairs.json")
    prompts = requests(info)
    for i in range(4):
        for j, k in enumerate(prompts):
            key = k + str(i)
            old = history[k][-1][0]
            try:
                failures = probes(k, old)
            except Exception as e:
                failures = ["runtime error " + type(e).__name__]
            instruction = prompts[k]
            if k == "design":
                instruction = (
                    "Generate 5 new JSON triples [condition, replacement, rival]. Allowed conditions ONLY knn, field0, field10, all. Allowed replacements and rivals ONLY "
                    + " ".join(ARMS)
                    + ". Old policy on chose one of three actions. Replace a specified action with your alternative and compare with a rival. off is a retrained local withdrawal policy. knn was used 594 times and lost on aggregate to off. Audit what happens if you change that decision. Use distinct controls. Exact identifiers only. No description, only JSON."
                )
            challenge = (
                str(failures)
                if failures
                else "Try a different rule. Consider a single dominating table."
            )
            extra = {
                "match": "Paired alternative method ids can differ. Both sides must complete the target run. Find which identifiers to use.",
                "veto": "A zero effect is not an improvement. A uniformly positive effect is useful. Choose the mixed case criterion yourself. Use scale invariant logic.",
                "rival": "Make it sensitive to the SIGN. A hard comparison should expose a weak proposal.",
                "design": "The condition must differ from its replacement. Do not use on as a replacement.",
            }
            msg = (
                instruction
                + "\nReview from real tests: "
                + challenge
                + "\n"
                + extra[k]
                + "\nOutput only the requested "
                + ("JSON" if k == "design" else "function")
                + "."
            )
            args = (SYSTEM, msg, 188056 + 4 * i + j, 265, 0.17 + 0.16 * i)
            digest = sha256(json.dumps(args).encode()).hexdigest()
            if output:
                path = output / (key + ".json")
                text = local_request(path, *args).replace("\r", "")
                cache[key] = dict(text=text, sha=digest, utc=read(path)["utc"])
            if cache[key]["sha"] != digest:
                raise ValueError("repair drift " + key)
            text = cache[key]["text"]
            try:
                report = check(k, text)
            except Exception as e:
                report = {"error": type(e).__name__}
            history[k].append((text, report))
            if output:
                print(key, report, flush=True)
    if output:
        put(output / "repairs.json", cache)
    return history


if __name__ == "__main__":
    correct(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
