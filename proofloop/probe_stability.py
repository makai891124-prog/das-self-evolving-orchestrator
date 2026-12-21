"""Post-hoc replication with a disjoint seed range, on the same second-batch tables.
Matched identical decisions have zero contrast by construction.
"""

from pathlib import Path
import sys
import json
from .probe.learn import CAP, N, scenario, draws, context, select
from .reobserve.external import load, portfolio, DATA2, sheet


def confirm(folder):
    rule = load("selection")["best"]["all"]
    assert rule["paid"] == 4 and rule["tree"]["field"].startswith("score.")
    names, models, spec, gate = portfolio()
    seeds = range(2014000, 2014256)
    results = {}
    for key in DATA2:
        (X, y), pin = sheet(key, folder, load("blind")["pins"][key])
        matched = 0
        delta = []
        for seed in seeds:
            c = scenario((X, y if seed % 2 == 0 else -y), seed, CAP, N)
            choice = select(rule["tree"], context(c, models, spec["orders"]))
            if choice == "knn":
                matched += 1
                continue
            assert choice == "both"
            delta.append(draws(c, choice)[0] - draws(c, "knn")[0])
        results[key] = dict(
            identical=matched,
            trials=len(seeds),
            switched=len(delta),
            wins=sum(x < 0 for x in delta),
            losses=sum(x > 0 for x in delta),
            excess=sum(delta),
            contrasts=delta,
        )
    return results


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    result = confirm(folder)
    path = Path(__file__).parent / "reobserve/replication.json"
    if path.exists() and json.loads(path.read_bytes()) != result:
        raise ValueError("replication drift")
    (folder / "replication.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n"
    )
    print(
        {
            k: (r["switched"], r["wins"], r["losses"], r["excess"])
            for k, r in result.items()
        }
    )
