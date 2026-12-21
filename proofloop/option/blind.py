"""Freeze the two policies before obtaining any prospective results."""

from .learn import *
from ..decision.blind import recommend
from ..effects.source import step, key
from ..horizon.blind import fixed

NEW = {
    "records": (
        "HistData",
        26055118,
        dict(
            Arbuthnot=82,
            Breslau=100,
            DrinksWages=70,
            HalleyLifeTable=84,
            PearsonLee=746,
            Playfair1824=55,
        ),
    ),
    "society26": (
        "mosaicData",
        26072814,
        dict(
            Births2015=365,
            CPS85=534,
            Galton=898,
            Marriage=98,
            RailTrail=90,
            Utilities=117,
        ),
    ),
    "artifacts": (
        "folio",
        26091984,
        dict(bronze=369, cities=125, kommos=88, loire=332, verre=398, zuni=420),
    ),
}


def seal():
    if seal2() != read(PREVIOUS / "lock.json"):
        raise ValueError("v25 drift")
    files = list(HOME.glob("*.py")) + [
        HOME / (k + ".json") for k in ("model", "trained", "mirror", "mirror_model")
    ]
    files.extend(
        [
            PREVIOUS / "lock.json",
            HOME.parent / "ambiguity.py",
            HOME.parent / "ambiguity.json",
            HOME.parent / "instrument.py",
            HOME.parent / "instrument.json",
        ]
    )
    return {
        p.relative_to(HOME.parent)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in files
    }


def policies(off):
    return {
        k: v
        for name in ("trained", "mirror")
        for k, v in read(HOME / (name + ".json"))[str(off)]["policies"].items()
    }


def legacy(group, cap, off):
    # All old initial programs face every new rotation with the original mask.
    # Never substitute a more favourable reference.
    P = sum(extra(), [])
    chosen = recommend(P, off)["selected"]
    scores = Counter()
    for path in e.routes(e.bank(group, 23, off, cap)):

        def total(pair):
            a, b = pair
            x = key(a)
            y = (key(b)[0], x[1], x[2])
            p = a[:8] + (0,)
            q = b[:5] + (p[5], b[6], p[7], 0)
            v = w = 0
            for ev in path:
                p, _, (j, h) = step(x, p, ev)
                q, _, (k, l) = step(y, q, ev)
                if h != l:
                    raise ValueError("moving reference")
                v += ev[1][j].loss
                w += ev[1][k].loss
            return v, w

        for pair, s in zip(P, chosen):
            v, w = total(pair)
            scores["original"] += v
            scores["v25"] += w if s > 0 else v
            scores["paths"] += 1
    return dict(scores)


def static(t, k):
    if t.a == t.b:
        i, j = same(t)
    else:
        i, j = e.allot(k, t.pa, t.pb, t.ceiling)
    return i, j, 0, 0, 0


def summarize(T, rows, control, cap, off):
    result = Counter(
        dict(
            loss=0,
            calls=0,
            work=0,
            tools=0,
            changes=0,
            delayed=0,
            probes=0,
            decisions=0,
            win=0,
            harm=0,
        )
    )
    totals = []
    for n, (t, (i, j, steps, r, p)) in enumerate(zip(T, rows)):
        loss = value(t, i, j)
        if not cap and i + j != 6:
            raise ValueError("short queries")
        if n % 64 == 0:
            totals.append(0)
        totals[-1] += loss
        used = (t.a not in e.LOCAL) * i + (t.b not in e.LOCAL) * j
        if off and used:
            raise ValueError("withdrawal")
        result.update(
            loss=loss,
            calls=i + j,
            work=price(t, i, j),
            tools=used,
            decisions=steps,
            delayed=int(p > 0),
            changes=r,
            probes=p,
            win=int(loss < control[n]),
            harm=int(loss > control[n]),
        )
    return dict(**result, tables=totals, allocation=e.hash_of(rows))


def scramble(group, rows):
    # Destroy the link between a paid history and its allocation. Keep dose,
    # roles, table, price and action counts. Diagnostic only, never deployable.
    sets = {}
    alt = list(rows)
    for n, t in enumerate(group):
        sets.setdefault((n // 64, t.a, t.b, t.pa, t.pb, t.ceiling), []).append(n)
    for indices in sets.values():
        for a, b in zip(indices, indices[1:] + indices[:1]):
            alt[a] = rows[b]
    return alt


def panel(group, job, off, cap):
    T = list(tasks(group, job, off, cap))
    D = {f"k{k}": [static(t, k) for t in T] for k in range(7)}
    D["greedy"] = [run(t, "greedy") for t in T]
    for name, p in policies(off).items():
        D[name] = [run(t, p) for t in T]
        if name in ("2", "balanced"):
            D[name + "_silent"] = [run(t, p, True) for t in T]
            D[name + "_shuffled"] = scramble(T, D[name])
    base = [value(t, *z[:2]) for t, z in zip(T, D["k0"])]
    outputs = {k: summarize(T, rows, base, cap, off) for k, rows in D.items()}
    for name in ("2", "balanced"):
        if any(
            outputs[name][k] != outputs[name + "_shuffled"][k]
            for k in ("work", "calls", "tools", "decisions", "probes")
        ):
            raise ValueError("unmatched")
    if job == "23":
        for k in range(7):
            ref = fixed(group, 23, off, cap, k)
            cur = outputs[f"k{k}"]
            if (cur["loss"], cur["calls"], cur["tools"]) != (
                ref["loss"],
                ref["calls"],
                ref["tools"],
            ):
                raise ValueError("legacy split")
            if cap and cur["work"] != ref["cycles"]:
                raise ValueError("work drift")
    return outputs


def run_panel(tag, cache):
    if seal() != read(HOME / "lock.json"):
        raise ValueError("not frozen")
    path = HOME / (tag + ".json")
    known = read(path) if path.exists() else {}
    with patch.dict(PANELS, NEW):
        groups, clock, info = acquire(tag, cache, known)
    outcomes = {}
    for cap, off in product((False, True), repeat=2):
        group = groups[off]
        scores = {job: panel(group, job, off, cap) for job in JOBS}
        metrics = legacy(group, cap, off)
        direct = {k: fixed(group, k, off, cap) for k in (e.LOCAL if off else ARMS)}
        outcomes[str((cap, off))] = dict(legacy=metrics, scores=scores, direct=direct)
        d = scores["23"]
        print(
            tag,
            cap,
            off,
            round(metrics["original"] / metrics["paths"]),
            [d[k]["loss"] for k in ("k0", "k6", "2", "balanced", "balanced_silent")],
            flush=True,
        )
    put(path, dict(sources=info, telemetry=clock, outcomes=outcomes))


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HOME / "lock.json", seal())
    else:
        run_panel(sys.argv[1], Path(sys.argv[2]))
