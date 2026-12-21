"""Read only public v31 receipts. Counts are paired outcomes, not independent draws."""

from collections import Counter
from pathlib import Path
import json

P = Path(__file__).resolve().parent
names = ("bits", "bbob", "graphs", "tables")


def load(p):
    return json.loads(p.read_bytes())


def pairs(items):
    return tuple(map(sum, zip(*items, strict=True)))


def main():
    records = {
        (k, o): load(P / "conditions" / (k + ".json"))[o]
        for k in names
        for o in ["False", "True"]
    }
    for key in ["all", "stable", "shifted", *names, "False", "True"]:
        group = [
            r[key if key in ("stable", "shifted") else "all"]
            for (n, o), r in records.items()
            if key in (n, o, "all", "stable", "shifted")
        ]
        print(
            key,
            sum(g["n"] for g in group),
            {
                k: pairs(g["new_vs"][k] for g in group)
                for k in (
                    "original",
                    "strict",
                    "previous",
                    "near",
                    "verify",
                    "forget",
                    "unconditional",
                    "first_no_check",
                )
            },
        )
        if key == "all":
            for label in ("learned", "strict", "ablations"):
                print(label, dict(sum((Counter(g[label]) for g in group), Counter())))
    print("twins", sum((Counter(g["twins"]) for g in records.values()), Counter()))
    for k in ("18", "25"):
        print(
            k,
            pairs(
                r["families"][k]["new_vs"]["near"]
                for (n, o), r in records.items()
                if n == "bits"
            ),
        )
    opportunity = [
        d for n in names for d in load(P / ("opportunity31_" + n + ".json")).values()
    ]
    for state in ["all", "stable", "shifted"]:
        print(
            "36",
            state,
            {k: pairs(t[k][state] for t in opportunity) for k in opportunity[0]},
        )
    follow = load(P / "scope31" / "results.json")
    for name in follow["True"]["results"]:
        print(
            name,
            [
                pairs(r["results"][name][key]["total"] for r in follow.values())
                for key in ("current", "reallocated")
            ],
        )


if __name__ == "__main__":
    main()
