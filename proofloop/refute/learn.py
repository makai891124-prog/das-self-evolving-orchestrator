"""Stream a new routing head on top of the frozen v37 model. Hold out entire new panels."""

from .induce import *


def variables(cfg, e):
    values = checked(decode(cfg["feature"], "feature"), e, "feature")
    return {"bias": 1, **{f"u{i}": x for i, x in enumerate(values)}}


def training():
    cfg = read(HOME / "chosen.json")
    history = Online()
    empty = Online()
    runs = []
    for k in ["20_halton", "20_random", "21_halton", "21_random"]:
        c = Counter()
        for group in interleave([old_stream(t, k) for t in TAGS]):
            e = tuple(r["delta"]["v31"] for r in group[:4])
            y = [r["delta"]["v31"] for r in group[4:]]
            x = variables(cfg, e)
            m = {"bias": 1}
            pred = weights(history.weights, x) > 0
            none = weights(empty.weights, m) > 0
            c.update(
                groups=1, choose=int(pred), net=pred * sum(y), without=none * sum(y)
            )
            # Lock the complete group decision before releasing its four labels.
            for z in y:
                history.observe(x, z)
                empty.observe(m, z)
        runs.append(
            dict(panel=k, prequential=c, head=history.save(), mute=empty.save())
        )
        runs[-1] = json.loads(json.dumps(runs[-1]))
        print(k, c, runs[-1]["head"]["weights"])
    put(HOME / "heads.json", runs)


def gate(head, cfg, e):
    return int(weights(head["head"]["weights"], variables(cfg, e)) > 0)


def observe38(e, cfg):
    f = decode(cfg["masks"][0][2], "show")
    s, empty = attempt(f, e, "show")
    alarm = flag(decode(cfg["judge"]["program"], "object"), e, s)
    return s, int(alarm), int(empty)


def decisions(e, prev, cfg, heads):
    s, alarm, empty = observe38(e, cfg)
    fake = checked(decode(cfg["changes"][0][2], "vary"), e, "vary")
    model = heads[-1]

    def use(z):
        return gate(model, cfg, z)

    move = use(e)
    choices = dict(
        archive=0,
        v37=1,
        majority=int(sum(e) > 0),
        blind=int(model["mute"]["weights"].get("bias", 0) > 0),
        other=use(prev),
        fabricated=use(fake),
        filtered=use(s),
        corrected=move if alarm else use(s),
    )
    return dict(
        move=move,
        controls=choices,
        seen=list(s),
        discarded=empty,
        alarm=alarm,
        fiction=list(fake),
        stages=[gate(h, cfg, e) for h in heads],
    )


if __name__ == "__main__":
    training()
