"""After unsealing. Test whether replacing an instrument changes signed decisions.
Fresh scores are read only for audit. No policy is fitted here.
"""

from .decision.blind import *


def diagnostic():
    selected = read(HERE / "repair.json")
    panels_ = extra()
    rows = {}
    for off in (False, True):
        r = selected[str(off)]["selected"]
        schema = read(HOME / "policy.json")["schema"]
        f = getter(schema[r["channel"]])
        seq = experiment(off)
        diag = read(HOME / "switch.json")["isolated" if off else "policy"]
        (axis,) = diag["disabled"]
        raw = [[list(vars(v).values()) for v in menu] for _, menu in seq]
        erased = events(zero(raw, axis))
        result = []
        for tag, P in zip(LATER, panels_):
            actual = read(HERE / (tag + ".json"))
            if not all(
                [(x[2], x[3].loss) for x in run_one(v, seq)]
                == [(x[2], x[3].loss) for x in run_one(v, erased)]
                for pair in P
                for v in pair
            ):
                raise ValueError("changed causal outcome")

            def votes(stream):
                D = signals(traces(P, stream, [f]), 0)
                return actions(
                    [coded(r["src"], x, r.get("coef", (1, 0))) for x in D], r["table"]
                )

            old_, new = votes(seq), votes(erased)
            if old_ != actual["actions"][int(off)]["selected"]:
                raise ValueError("replay")
            result.append(
                dict(
                    tag=tag,
                    switched=old_.count(1),
                    after=new.count(1),
                    flipped=sum((x > 0) != (y > 0) for x, y in zip(old_, new)),
                )
            )
        rows[str(off)] = result
    return rows


if __name__ == "__main__":
    audit = diagnostic()
    put(Path(__file__).with_name("instrument.json"), audit)
    print(audit)
