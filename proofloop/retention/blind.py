"""Precommitted fresh instances, prefix interventions and cross-episode retention."""

from .cuts import *
from hashlib import sha256

PANELS29 = {
    "agridat": {
        "archbold.apple": 120,
        "caribbean.maize": 612,
        "christidis.competition": 270,
        "heady.fertilizer": 648,
    },
    "Stat2Data": dict(
        AHCAvote2017=430, FaithfulFaces=170, FirstYearGPA=219, Handwriting=204
    ),
    "wooldridge": dict(ceosal1=209, crime3=106, hprice1=88, infmrt=102),
}
TRAIN = "prior replies generations cells population recovered choice cuts".split()


def seal():
    check()
    paths = (
        list(ROOT29.glob("*.py"))
        + [ROOT29 / (name + ".json") for name in TRAIN]
        + [HOME28 / "freeze.json", HOME28.parent / "closure_reduce.py"]
    )
    return {
        p.relative_to(ROOT29.parents[1])
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(paths)
    }


def panel(tag, xy, off, rev, day=None):
    if tag == "tables":
        for i, (name, m) in enumerate(xy.items()):
            d = m[0].shape[1]
            if day is None:
                for j, sign in product(range(2), [1, -1]):
                    yield tag, name, off, Table(m, sign), choices(
                        d, 2930000 + 100 * i + 10 * j + sign, off
                    ), rev
            else:
                yield tag, name, off, Table(m, 1 if day < 3 else -1), choices(
                    d, 2970000 + 100 * i + day, off
                ), rev
    else:
        cls, n, dims, first = (
            (Black, 24, [4, 12], 34) if tag == "bbob" else (Bits, 17, [32, 64], 20)
        )
        for i in range(1, n + 1):
            if day is None:
                for d, s in product(dims, range(first, first + 3)):
                    yield tag, str(i), off, cls(i, d, s), choices(
                        d, 2950000 + i * 1000 + 10 * d + s, off
                    ), rev
            else:
                d = dims[-1]
                yield tag, str(i), off, cls(i, d, first + 3 + int(day >= 3)), choices(
                    d, 2980000 + i * 100 + day, off
                ), rev


def sequences(tag, xy, off, program, rules):
    state = None
    doc = []
    for day in range(6):
        b = Batch(list(panel(tag, xy, off, False, day)))
        cold = b.play(program, record=True)
        warm, nextstate = b.play(program, seed=state, continuation=True)
        if day:
            cert = [bool(trim(r["prefix"] + [r["last"][0]], rules)) for r in cold]
            if any(
                k and (x["path"] != y["path"] or x["loss"] != y["loss"])
                for x, y, k in zip(cold, warm, cert)
            ):
                raise ValueError("carry certificate")
            ablations = {}
            for i in range(2):
                keep = list(state)
                keep[i] = np.zeros_like(keep[i])
                ablations["omit_" + "ab"[i]] = delta(b.play(program, seed=keep), cold)
            doc.append(
                dict(
                    day=day,
                    carry_vs_reset=delta(warm, cold),
                    certified=sum(cert),
                    partial=ablations,
                )
            )
        state = nextstate
    return doc


def contrast(b, choice, rules, probes, engine, plan):
    p = choice["selected"]
    live = b.play(p, record=True)
    effects = {}
    score = []
    for r, (_, name, off, obj, d, rev) in zip(live, b.rows):
        fixed = {
            k: solve(k, obj, rev, off, d)[0]
            for k in ("original", "chosen", "unconditional", "equal", "near", "far")
        }
        fixed["v28"] = run_reduced(obj, d, rev, engine, plan)[0][0]
        score.append(dict(learned=r["loss"], **fixed))

    def add(name, alt):
        effects[name] = delta(live, alt)
        for s, r in zip(score, alt):
            s[name] = r["loss"]

    for mode in choice["erase"]:
        add(mode, b.play(p, mode=mode))
    for j, z in enumerate(choice["changes"]):
        add("shift" + str(j), b.play(p, offset=z))
        add("raw_shift" + str(j), b.play(choice["previous"], offset=z))
    prev = b.play(choice["previous"])
    add("previous", prev)
    for j, z in enumerate(choice["changes"]):
        effects["raw_origin" + str(j)] = delta(
            prev, b.play(choice["previous"], offset=z)
        )
    for key, flag in choice["probes"].items():
        if "error" not in flag:
            masks = [
                interpret(decode(probes[key]["text"], "probe"), r["prefix"])
                for r in live
            ]
            if not all(
                type(m) == list and all(type(i) == int and 0 <= i < 13 for i in m)
                for m in masks
            ):
                raise ValueError("probe bounds")
            add(key, b.play(p, mask=masks))
    hist = Counter()
    cases = set()
    hit = set()
    for j in range(13):
        alt = b.play(p, mask=[[j]] * len(live))
        effects["delete" + str(j)] = delta(live, alt)
        v = {
            (i, diff(r["loss"], s["loss"]))
            for i, (r, s) in enumerate(zip(live, alt))
            if diff(r["loss"], s["loss"])
        }
        cases.update(v)
        if j in choice["cover"]:
            hit.update(v)
    hist.update(
        witnesses=len(cases),
        found=len(hit),
        missed=len(cases - hit),
        duplicates=sum(r["repeat"] for r in live),
    )
    masks = [trim(r["prefix"] + [r["last"][0]], rules) for r in live]
    cut = b.play(p, mask=masks)
    if any(x["path"] != y["path"] or x["loss"] != y["loss"] for x, y in zip(cut, live)):
        raise ValueError("pruning counterexample")
    hist.update(
        omitted=sum(map(len, masks)),
        shortened=sum(bool(v) for v in masks),
        total=14 * len(live),
    )
    lengths = Counter(14 - len(m) for m in masks)
    add("certified", cut)
    return score, effects, hist, lengths


def launch(tag, cache):
    if seal() != read(ROOT29 / "freeze.json"):
        raise ValueError("not sealed")
    dest = ROOT29 / (tag + ".json")
    choice = read(ROOT29 / "choice.json")
    probes = read(ROOT29 / "replies.json")
    rules = read(ROOT29 / "cuts.json")["rules"]
    if certify(choice["selected"]) != rules:
        raise ValueError("unproven")
    engine = read(HOME28 / "induced.json")
    plan = compile_trace(engine)
    xy = {}
    report = dict(sources={})
    if tag == "tables":
        known = read(dest)["sources"] if dest.is_file() else {}
        report["sources"], xy = tables(cache, PANELS29, known)
        if known and set(known) != set(report["sources"]):
            raise ValueError("table set")
        print("replay", len(xy), "tables", flush=True)
    for off in (False, True):
        grouped = defaultdict(list)
        summary = defaultdict(Counter)
        hist = Counter()
        lengths = Counter()
        for rev in (False, True):
            b = Batch(list(panel(tag, xy, off, rev)))
            scores, effects, hists, lens = contrast(
                b, choice, rules, probes, engine, plan
            )
            for row, r in zip(b.rows, scores):
                grouped[row[1]].append(r)
            for k, v in effects.items():
                summary[k].update(v)
            hist.update(hists)
            lengths.update(lens)
            print(tag, off, rev, len(scores), hists, flush=True)
        seq = sequences(tag, xy, off, choice["selected"], rules)
        units = {k: meanrow(v) for k, v in grouped.items()}
        total = meanrow(sum(grouped.values(), []))
        report[str(off)] = dict(
            total=total,
            units=units,
            tests=summary,
            hist=hist,
            lengths=lengths,
            follow=seq,
        )
        print(tag, off, total["mean"], flush=True)
    put(dest, report)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT29 / "freeze.json", seal())
    elif sys.argv[1] in ("bbob", "tables", "bits"):
        launch(sys.argv[1], Path(sys.argv[2]))
    else:
        raise ValueError("unknown panel")
