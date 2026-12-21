"""Diagnose input rank and counterfactual blindness of earlier attempts."""

from .lab import *


def sensory(s, tests):
    count = 0
    cost = 0
    for a, b, k, u, v in tests:
        if k in (0, 6):
            continue
        y = after(s, a, b, k, u, v)
        count += int(y != after(s, b, a, k, u, v))
        cost += int(y != after(s, a, b, k, v, u))
    return dict(data_changes=count, price_changes=cost)


def repair(folder, dest=None):
    if dest:
        from orchestrator.adapt_history import local_request

        dest.mkdir(parents=True, exist_ok=True)
    tests = real_probes(load(folder))
    notes = generate(folder)
    for j, (s, r) in enumerate(notes["adjust"]):
        if "error" not in r:
            try:
                r.update(sensory(s, tests))
            except Exception as exc:
                r["error"] = type(exc).__name__
    bank = {} if dest else read(HERE / "corrections.json")
    for i in range(5):
        for j, k in enumerate(("trial", "adjust")):
            key = k + str(i)
            previous = notes[k][-1][1]
            errors = sum("error" in r for _, r in notes[k])
            start = (
                "On real pilot data, "
                + str(errors)
                + " previous designs crashed. Last diagnostic: "
                + str(previous)[:170]
                + ". "
            )
            if k == "trial":
                prompt = "Write def trial(g,u,v): The input g is a FLAT list of SIGNED INTEGERS like [3,-5,20,-11,60,8]. Use sum(g), min(g), or counts of positive entries to choose experimental splits for A and B. Positive favors A. u,v are INTEGER CPU costs per query for A,B. Return a short list of candidate allocations to A between 0 and 6 inclusive, B gets the balance. Use single digits and if/else, no divisions. Probe tradeoffs."
            else:
                prompt = "Write def adjust(x,y,k,u,v): after spending k of 6 queries on A and the rest on B in each of 32 independent pilot jobs, allocate the NEXT six queries. x and y are FLAT lists of 32 integer improvements for A,B. Higher is better. Return a SINGLE integer 0 through 6 for A. u and v are positive CPU costs of A and B. A useful algorithm should change its decision if x and y are swapped. Use sum or counts, compare gains and costs. A zero from an untested option is unknown. No comments."
            args = (
                SYSTEM,
                start + prompt + " Only one short function.",
                191101 + i * 2 + j,
                198,
                0.08 + 0.145 * i,
            )
            sig = sha256(json.dumps(args).encode()).hexdigest()
            if dest:
                path = dest / (key + ".json")
                text = local_request(path, *args).replace("\r", "")
                bank[key] = dict(sha=sig, text=text, utc=read(path)["utc"])
            if bank[key]["sha"] != sig:
                raise ValueError("repair drift")
            s = bank[key]["text"]
            try:
                result = (
                    probe_screen(s)
                    if k == "trial"
                    else {**adjust_screen(s, tests), **sensory(s, tests)}
                )
            except Exception as exc:
                result = {"error": type(exc).__name__ + " " + str(exc)[:80]}
            notes[k].append((s, result))
            if dest:
                print(key, result, flush=True)
    if dest:
        put(dest / "corrections.json", bank)
    return notes


if __name__ == "__main__":
    d = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    r = repair(Path(sys.argv[1]), d)
    put((d or HERE) / "checks.json", r)
