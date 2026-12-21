"""Aggregate public paired receipts. Input generation and the optimizer are not needed."""

from pathlib import Path
from collections import Counter
import json

P = Path(__file__).resolve().parent
TAGS = ("bits", "bbob", "cuts", "routes")


def read(p):
    return json.loads(p.read_bytes())


def report(data):
    def sum_by(period, name):
        return [sum(z) for z in zip(*(r[str(period)][name] for r in data), strict=True)]

    return dict(
        n=sum(r["n"] for r in data),
        moves=dict(sum((Counter(r["moves"]) for r in data), Counter())),
        audit=dict(sum((Counter(r["audit"]) for r in data), Counter())),
        current={name: sum_by(0, name) for name in data[0]["0"]},
        periods={
            name: [sum_by(h, name) for h in (0, 1, 2, 4)] for name in data[0]["1"]
        },
    )


def run():
    panels = {k: read(P / "frames" / (k + ".json")) for k in TAGS}
    summary = {}
    for key in ("all", "stable", "shifted", "True", "False", *TAGS):
        data = [
            records[key if key in ("stable", "shifted") else "all"]
            for name, panel in panels.items()
            for flag, records in panel.items()
            if key in (flag, name, "all", "stable", "shifted")
        ]
        summary[key] = report(data)
    for k in ("18", "25"):
        summary["bits" + k] = [
            sum(a)
            for a in zip(
                *[
                    [int(x["delta"]["near"] == v) for v in (1, -1, 0)]
                    for block in panels["bits"].values()
                    for x in block["records"]
                    if x["problem"] == k
                ]
            )
        ]
    return summary


if __name__ == "__main__":
    print(json.dumps(run(), indent=1))
