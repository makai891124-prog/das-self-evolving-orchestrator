"""Account separately for a solver, a shortcut and a direct query cache."""

from .rejoin.blind import *
from .account33 import total


def overview(items):
    scores = {k: total([d[k] for d in items]) for k in ("all", "stable", "changed")}
    verify = total([d["verify"] for d in items])
    actions = [v for k, v in verify.items() if k not in ("initial", "chosen")]
    merged = total(actions)
    naive = verify["initial"]
    adaptive = verify["chosen"]
    stress = {
        key: total([d["prior_stress"][key]["stats"] for d in items])
        for key in ("initial", "frozen")
    }
    cost = {}
    for name, c in [
        ("actions", merged),
        ("history", adaptive),
        ("model_default", naive),
    ]:
        if (
            c["n"] * 4 != c["replay_calls"]
            or c["learned_calls"] + c["frozen_avoid"] != c["replay_calls"]
        ):
            raise ValueError("count")
        cost[name] = dict(
            votes=reviews(
                [c["n"], c["frozen_stop"], c["frozen_error"], c["frozen_avoid"]]
            ),
            additional_calls_saved=c["memo_calls"] - c["both_calls"],
            exact_errors=c["both_wrong"] + c["learned_wrong"],
        )
    return dict(**scores, queries=merged, individual=verify, stress=stress, cost=cost)


def main():
    if read(HOME / "freeze.json") != seal34():
        raise ValueError("drift")
    data = {t: read(HOME / (t + ".json")) for t in TAGS}
    for v in data.values():
        for q in v.values():
            if summarize(q["records"]) != q["all"]:
                raise ValueError("totals")
    domains = {k: overview(list(v.values())) for k, v in data.items()}
    settings = {k: overview([d[k] for d in data.values()]) for k in data["bits"]}
    combined = overview([q for d in data.values() for q in d.values()])
    passes = {}
    for k, s in settings.items():
        for label in ["stable", "changed"]:
            a, b, _ = s[label]["point"]["v31"]
            passes[k + "_" + label] = a > b
        for label, v in s["all"]["paid"].items():
            passes[k + "_cost_" + label] = all(
                v[n][0] >= v[n][1] for n in ["near", "original"]
            )
    safety = (
        all(
            not v["frozen_error"] and not v["both_wrong"] and not v["learned_wrong"]
            for v in combined["individual"].values()
        )
        and combined["stress"]["frozen"][2] == 0
    )
    beats_cache = safety and all(
        z["additional_calls_saved"] > 0 for z in combined["cost"].values()
    )
    result = dict(
        solver_pass=all(passes.values()),
        tests=passes,
        shortcut_empirical_pass=safety,
        additional_savings_over_cache=beats_cache,
        combined=combined,
        settings=settings,
        domains=domains,
    )
    print(result["solver_pass"], safety, beats_cache, combined["all"]["point"]["v31"])
    put(HOME.parent / "review34.json", result)


if __name__ == "__main__":
    main()
