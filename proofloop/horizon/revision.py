"""Refute duplicated programs, then elicit short policies with failure feedback."""

from .evolve import *


def revise(groups, folder=None):
    cache = {} if folder else read(ROOT / "changes.json")
    initial = read(ROOT / "fit.json")
    original = read(ROOT / "generation.json")
    unique = {}
    for key, trial in initial["stages"][-1]["scores"].items():
        s = original[key]["text"]
        if s not in [v[0] for v in unique.values()]:
            unique[key] = (s, [json.loads(p) for p in trial])
    history = [streams(g) for g in groups]
    reports = []
    errors = {}

    def evaluate():
        stats = {key: search(history, s, pairs) for key, (s, pairs) in unique.items()}
        rank = []
        for key, row in stats.items():
            for pair, r in row.items():
                if r["changed"] and r["expiries"]:
                    rank.append(
                        (min(r["net"]), sum(r["net"]), sum(r["memory"]), key, pair)
                    )
        rank.sort(reverse=True)
        return stats, rank

    scores, ranking = evaluate()
    reason = "Repeated identical code. On first three suites top active actor gained 265345 then lost 435759 and 1158647. No expiration in 36 streams."
    for i in range(3):
        experiments = initial["stages"][i]["designs"]
        for j in range(4):
            key = "repair" + str(i) + str(j)
            prompt = (
                "Output a short Python function only. def use(x,y,a,b,t,d,k): x,y are integer cumulative gains for A and B, a,b their real query counts. t blocks since pilot, d domain shifts, k first allocation. A and B split 6 calls. Return one integer from 0 to 6 for A, or -1 to retire and revert to B forever. Invent an evidence-driven stopping rule to limit stale information. The previous test lost 549244 from borrowing, and a 1:5 test on different domains lost 35972. "
                + reason
                + " "
                + [
                    "Look for negative transfer or unequal rates.",
                    "Distinguish zero evidence from ties.",
                    "Use a conservative memory lifetime.",
                    "Try a short unconventional conditional.",
                ][j]
                + " Use at most three if statements, integer operations, no comments. Code only."
            )
            s = request(
                folder, cache, key, prompt, 214133 + i * 4 + j, 175, 0.16 + 0.18 * j
            )
            try:
                test = search(history, s, experiments)
                if s in [v[0] for v in unique.values()]:
                    raise ValueError("repeat")
                unique[key] = (s, experiments)
            except Exception as e:
                errors[key] = type(e).__name__
            if folder:
                print(key, errors.get(key, "accepted"), flush=True)
        scores, ranking = evaluate()
        if ranking:
            label, pair = ranking[0][-2:]
            best = scores[label][pair]
            reason = (
                "Last best net gains by suite "
                + str(best["net"])
                + ". Gains after initial block "
                + str(best["memory"])
                + ", observed first retirements at blocks "
                + str(best["expiries"][:10])
                + ". Improve worst suite."
            )
        else:
            reason = "No valid retirement that changes its action on zeroing observations yet. Try comparing gains then retiring."
        reports.append(dict(best=ranking[:3], reason=reason))
        if folder:
            print(reason, flush=True)
    if folder:
        put(folder / "changes.json", cache)
    if not ranking:
        raise ValueError("no active policy")
    return dict(stages=reports, invalid=errors, scores=scores, best=ranking[0])


def programs():
    src = {**read(ROOT / "generation.json"), **read(ROOT / "changes.json")}
    fit = read(ROOT / "revised.json")
    label, pair = fit["best"][-2:]
    return (label, src[label]["text"], *json.loads(pair)), [
        (src[k]["text"], *json.loads(p))
        for k, row in fit["scores"].items()
        for p in row
    ]


if __name__ == "__main__":
    folder = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    r = revise(old(Path(sys.argv[1])), folder)
    put((folder or ROOT) / "revised.json", r)
    print(r["best"])
