"""Out-of-panel transfer. Recombine old distinctions only after testing their consequences."""

from .learn import *


def proposals():
    # Use only the first study to invent predicates. Their role and clock may change later.
    rules = read(HERE / "rules.json")
    bank = {}
    for k in range(5):
        for name, rec in rules["history"][k]["cases"].items():
            for edit in rec["edits"]:
                h, j, u, side, m = edit["rule"]
                for a in (h, None):
                    key = (a, j, u, side, m)
                    bank.setdefault(key, [k, name])
    return [(k, v) for k, v in bank.items() if k[-1] != 0]


def expand(model):
    return [[t, *p[1:]] for p in model for t in (range(5) if p[0] is None else [p[0]])]


def score(db, ids, model):
    z, _ = db.path(ids, expand(model))
    y = db.top[z[-1]]
    net = int(y.sum())

    def lower(unit):
        return net - max(0, int(np.bincount(unit[ids], weights=y).max()))

    return (min(lower(db.dom), lower(db.panel)), net, -len(model)), y


def evolve(db, ids, bank, start):
    model = list(start)
    steps = []
    while True:
        key, base = score(db, ids, model)
        best = key
        choice = None
        # Removing a split restores sharing. Generalizing its timing restores time sharing.
        moves = [("forget", i, model[:i] + model[i + 1 :]) for i in range(len(model))]
        for j, (p, origin) in enumerate(bank):
            if p not in model:
                moves.append(("borrow", j, model + [p]))
        for action, j, candidate in moves:
            pair, y = score(db, ids, candidate)
            if pair > best:
                best = pair
                choice = (candidate, action, j, y)
        if not choice:
            break
        updated, action, j, y = choice
        delta = y - base

        def first(mask):
            k = np.flatnonzero(mask)
            return db.ids[ids[k[0]]] if len(k) else None

        steps.append(
            dict(
                action=action,
                proposal=bank[j] if action == "borrow" else model[j],
                before=key,
                after=best,
                rescued=int((delta > 0).sum()),
                injured=int((delta < 0).sum()),
                support=first(delta > 0),
                refutation=first(delta < 0),
            )
        )
        model = updated
    return model, steps


def train():
    db = Corpus()
    bank = proposals()
    log = []
    model = []
    for i in range(5, 10):
        ids = np.flatnonzero((db.block >= 5) & (db.block <= i))
        test = np.flatnonzero(db.block == i)
        before = db.measure(test, expand(model))
        model, steps = evolve(db, ids, bank, model)
        log.append(dict(stage=i, before=before, changes=steps, model=expand(model)))
        print(
            "SHARE46",
            i,
            before["result"],
            [z["action"] for z in steps],
            score(db, ids, model)[0],
            flush=True,
        )
    checks = []
    for i in range(len(model)):
        q = model[:i] + model[i + 1 :]
        checks.append(
            dict(
                without=model[i],
                effect=impact(db, ids, expand(model), expand(q), "pay"),
            )
        )
    # Control with all model-generated cuts removed, then refit with the same ordered blocks.
    analytic = [p for p in bank if p[0][1] < 90]
    no = []
    if len(bank) == len(analytic):
        no = model
    else:
        for i in range(5, 10):
            no, _ = evolve(
                db, np.flatnonzero((db.block >= 5) & (db.block <= i)), analytic, no
            )
    put(
        HERE / "transfer.json",
        dict(
            proposals=bank,
            log=log,
            program=model,
            checks=checks,
            model=expand(model),
            without_model=expand(no),
        ),
    )


if __name__ == "__main__":
    train()
