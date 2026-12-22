"""Detect behaviourally null programs, propose interventions and mine refutations."""

from .learn import *


def candidates(out):
    vals = out.reshape(3, D, 4, -1)
    bydom = vals.sum(0)
    allscores = bydom.sum(0)

    def trim(z):
        return z.sum(0) - np.maximum(np.sort(z, axis=0)[-2:], 0).sum(0)

    safe = trim(bydom)
    low = vals.sum(1).min(0)
    ab, s, l, r = np.indices(out.shape[2:]).reshape(4, -1)
    # Require physical alternatives on every front. Count-only hypotheses
    # are deliberately retained as negative controls.
    eligible = (l != r) & (low[3] > 0)

    def pick(mask, *keys):
        ids = np.flatnonzero(mask & eligible)
        for key in keys:
            ids = ids[key[ids] == key[ids].max()]
        j = ids[0]
        return [int(x[j]) for x in (ab, s, l, r)]

    def select(mask):
        return pick(
            mask,
            np.minimum(safe[:3], low[:3]).min(0),
            safe[:3].min(0),
            low[:3].min(0),
            allscores[:3].min(0),
            allscores[0],
        )

    return dict(
        qualified=select(eligible),
        project=select(ab >= 4),
        reaction=select(ab < 4),
        model=select(s >= 15),
        no_model=select(s < 15),
        invest=pick(ab >= 4, allscores[:3].min(0), allscores[0]),
        exploit=pick(eligible, allscores[:3].min(0), allscores[0]),
        induced=pick(eligible, allscores[1:3].min(0), allscores[0]),
        static_menu=select((l >= 4) & (r >= 4)),
    )


def ablate(plan, k):
    ab, s, l, r = plan
    return [ab % 4 if k == 0 else ab - ab % 4 if k == 1 else 0, s, l, r]


def label(obj, x):
    return obj["models"]["project"] if on(obj["gate"], x) else obj["fixed"]


def counter(plan, data, rows):
    # Refute by finding the most harmful family withdrawal, a cheaper
    # precommitment, and the best fixed second action from all eight.
    Y, M, B, _ = data
    result = plan_values(plan, data)
    j, s, l, r = plan
    actual = result[:, 0]
    alt = Y[:, j]
    gain = np.sign(alt - actual[:, None])
    k = int(gain.sum(0).argmin())
    duel = np.sign(result[:, 1:] - actual[:, None])
    total = np.zeros((D, 3), np.int32)
    for h, a in enumerate(groups(rows) % D):
        total[a] += duel[h]

    def refute(q):
        u = sorted(range(D), key=lambda a: (-total[a, q], a))
        drop = [a for a in u[:2] if total[a, q] > 0]
        return dict(
            domains=[DOMAINS[a] for a in drop],
            remaining=int(total[:, q].sum() - sum(total[a, q] for a in drop)),
        )

    # Pairs agreeing at the deployed signal yet requiring opposite actions.
    y = np.sign(alt[:, l] - alt[:, r])
    most = {}
    for i, rec in enumerate(rows):
        if y[i]:
            k0 = (tuple(rec["obs"][j]), int(y[i]))
            most.setdefault(k0, rec["id"])
    same = sorted(
        [
            [a, most[(z, -1)]]
            for (z, sign), a in most.items()
            if sign == 1 and (z, -1) in most
        ]
    )
    return dict(
        adversary=k,
        margin=int(gain[:, k].sum()),
        remove=[refute(q) for q in range(3)],
        alias=int((M[:, j, l] == M[:, j, r]).sum()),
        collisions=len(same),
        examples=same[:3],
    )


def repair(rows):
    past = []
    out = 0
    audits = []
    frozen = read(HERE / "updates.json")
    for wave in sorted(set(r["id"][0] for r in rows)):
        part = [r for r in rows if r["id"][0] == wave]
        grid_now = grid(part)
        pre = {}
        if audits:
            for name, plan in audits[-1]["models"].items():
                z = plan_values(plan, grid_now)
                pre[name] = np.sign(z[:, 1:] - z[:, 0, None]).sum(0).tolist()
        past += part
        out = out + stats(part, grid_now)
        data = grid(past)
        models = candidates(out)
        old = choices(out)
        if wave < len(frozen):
            assert old == frozen[wave]["models"]
        fixed = old["fixed"]
        q, notes = gate(past, models["project"], fixed, data)
        attack = counter(models["project"], data, past)
        alias = counter(old["robust"], data, past)["alias"]
        item = dict(
            n=len(part),
            models=models,
            fixed=fixed,
            old=old,
            pre=pre,
            gate=q,
            audit=notes,
            attack=attack,
            old_alias=alias,
        )
        print(
            "REPAIR49",
            wave,
            len(past),
            alias,
            models["project"],
            q,
            notes,
            attack["margin"],
            flush=True,
        )
        audits.append(item)
    return audits


if __name__ == "__main__":
    put(HERE / "repairs.json", repair(list(history(Path(sys.argv[1])))))
