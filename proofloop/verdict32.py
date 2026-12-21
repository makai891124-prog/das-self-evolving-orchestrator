"""Post-test accounting. Use the frozen learned predicate for a fixed comparator.
The rule returns only a decision about paired wins at the stated horizon.
"""

from .frame_summary import run, read, P, TAGS
from .frames.bench import gate, lock, ROOT32
from .frame_retest import check
from collections import Counter
import json


def decide32(w, l, t, cost):
    # Deliberately exchange the rival columns as an additional negative control.
    decision = gate(l, w, 0, w + l + t, cost, cost)
    if decision != gate(l, w, w + l + t, 0, cost, cost):
        raise ValueError("changed opponent")
    return dict(win=w, loss=l, tie=t, strict_gain=decision)


def verdict():
    if lock() != read(ROOT32 / "freeze.json") or check() != read(P / "retest32.json"):
        raise ValueError("protocol drift")
    first = run()
    blocks = [
        block for tag in TAGS for block in read(P / ("rep32_" + tag + ".json")).values()
    ]
    result = {}
    for key in ("all", "stable", "shifted"):
        r = first[key]
        q = sum((Counter(b[key]) for b in blocks), Counter())

        def statement(name, cost=18):
            return decide32(q[name + "_1"], q[name + "_-1"], q[name + "_0"], cost)

        result[key] = dict(
            first_vs_v31=decide32(*r["current"]["v31"], 18),
            second_vs_v31=statement("v31"),
            repair_alone_second=statement("old_input"),
            same_task_near=[
                decide32(*v, h) for h, v in zip((18, 36, 54, 90), r["periods"]["near"])
            ],
            positions_second=[statement("phase" + str(i), 90) for i in range(4)],
            second_paid_near=statement("paid", 36),
            representation={
                k: q[k]
                for k in (
                    "n",
                    "altered",
                    "quantized_choice",
                    "quantized_queries",
                    "rank_choice",
                    "rank_queries",
                )
            },
        )
    r = result["all"]
    result["reject_whole_update"] = not (
        r["first_vs_v31"]["strict_gain"] and r["second_vs_v31"]["strict_gain"]
    )
    return result


if __name__ == "__main__":
    print(json.dumps(verdict(), indent=1))
