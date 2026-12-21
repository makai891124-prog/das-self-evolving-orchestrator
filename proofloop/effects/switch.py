"""Test learned probes against instrument removal. No new stream labels."""

from .controls import *


def zero(doc, j):
    return [
        [[0 if u == j else x for u, x in enumerate(a)] for a in menu] for menu in doc
    ]


def insensitive(P, plan, doc):
    reference = perceive(P, plan, doc)
    keys = [(j, x) for j, x in enumerate(zip(*reference))]
    target = keys[plan["channel"]][1]
    same = [j for j, x in keys if x == target]
    failed = {j: [] for j in same}
    # Which instruments can be altered without changing either actual action sequence?
    witness = {}
    for i in range(len(doc[0][0])):
        perturbed = zero(doc, i)
        changed = 0
        for pair in P:
            for v in pair:
                acts = lambda data: tuple(
                    u[2][0] for u in run_one(v, script(data, plan["word"]))
                )
                changed += acts(perturbed) != acts(doc)
        if changed:
            witness[str(i)] = dict(changed=changed)
            continue
        varied = perceive(P, plan, perturbed)
        errors = {}
        for j in same:
            n = sum(z[j] != x for z, x in zip(varied, target))
            if n:
                failed[j].append(i)
            errors[str(j)] = n
        witness[str(i)] = dict(changed=0, flips=errors)
    # A candidate must replicate the entire temporal signature before substitution.
    win = min(same, key=lambda j: (len(failed[j]), j))
    return dict(
        aliases=same,
        winner=win,
        witness=witness,
        disabled=failed[plan["channel"]],
        unresolved=failed[win],
    )


def select():
    P = sum(panels()[:3], [])
    data = {}
    for name, method in [("policy", "best"), ("isolated", "audited")]:
        book = read(HOME / (name + ".json"))
        plan = book["final"][method]
        data[name] = insensitive(P, plan, book["docs"][plan["index"]])
        print(name, data[name], flush=True)
    put(HOME / "switch.json", data)


if __name__ == "__main__":
    select()
