"""Persist trainable control weights separately from the base GGUFs."""

from .audit import *
from itertools import zip_longest

HEADS = ("base", "generated", "joint")


def interleave(groups):
    for row in zip_longest(*groups):
        for v in row:
            if v is not None:
                yield v


def restore_online(state):
    obj = Online()
    obj.raw.update(state["raw"])
    obj.weights.update(state["weights"])
    obj.seen = state["seen"]
    obj.updates = state["updates"]
    return obj


def update(state, features, label):
    obj = restore_online(state)
    pred = obj.observe(features, label)
    return pred, obj.save()


def route(checkpoint, features, head="joint"):
    return dot(checkpoint[head]["weights"], features[head]) > 0


def alarm(checkpoint, row):
    return dot(checkpoint["risk"]["weights"], row["x"])


def train(cache):
    boards = {t: read(cache / ("audit_" + t + ".json")) for t in TAGS}
    policies35 = {t: read(cache / ("policy_" + t + ".json")) for t in TAGS}
    log = {}
    models = {k: Online() for k in (*HEADS, "risk")}
    memory = []
    snapshots = []
    for key in boards["bits"]:
        panel = list(
            interleave([[row for row in policies35[t] if row[0] == key] for t in TAGS])
        )
        examples = list(interleave([boards[t][key] for t in TAGS]))
        metrics = Counter()
        for _, x, label in panel:
            for k in HEADS:
                pick = models[k].observe(x[k], label)
                metrics[k + "_picks"] += int(pick)
                metrics[k + "_balance"] += pick * label
        for row in examples:
            target = changed(row)
            pick = models["risk"].observe(row["x"], 1 if target else -1)
            metrics.update(
                alarm=int(pick), breaks=int(target), miss=int(target and not pick)
            )
        memory.extend(examples)
        checkpoint = {k: m.save() for k, m in models.items()}
        checkpoint["threshold"] = min(
            alarm(checkpoint, row) for row in memory if changed(row)
        )
        checkpoint["order"] = order_probes(memory)
        # Restore a serialized copy each round. No future label is used for a prior decision.
        import json

        checkpoint = json.loads(json.dumps(checkpoint))
        models = {k: restore_online(checkpoint[k]) for k in models}
        snapshots.append(checkpoint)
        log[key] = dict(
            solver=len(panel),
            pairs=len(examples),
            online=metrics,
            cut=checkpoint["threshold"],
            updates={k: v.updates for k, v in models.items()},
        )
        print(key, log[key], flush=True)
    put(HERE / "rounds.json", log)
    put(HERE / "stages.json", snapshots[:-1])
    put(HERE / "router.json", snapshots[-1])


if __name__ == "__main__":
    train(Path(sys.argv[1]))
