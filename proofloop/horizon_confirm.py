"""Prospective fourth cohort. Reopen fallible certificates after actual reversals."""

from .horizon import blind as b
from .horizon.settle import *
from .horizon.delay import sweep
from unittest.mock import patch

R = {
    "beaver": ("boot", 100, [1, 2, 3]),
    "Prestige": ("carData", 102, [1, 2, 3, 4]),
    "claridge": ("boot", 37, [1, 2]),
}
P = {
    "auto_insurance_price": 201,
    "first_principles_rydberg": 50,
    "strogatz_shearflow1": 400,
}


def challenge_rows(group):
    _, p = programs()
    return [record(r, *q) for r in streams(group) for q in p]


def reopen(folder):
    # Refit using the first three collections only. Preserve the previous rule for comparison.
    archives = []
    mismatches = []
    for tag in "rpd":
        d = read(ROOT / (tag + ".json"))
        dest = folder / ("plants" if tag == "r" else "blind")
        group = {}
        for k, info in d["sources"].items():
            rows = read(dest / (k + ".json"))["rows"]
            if hash_of(rows) != info["trace"]:
                raise ValueError("prior trace")
            group[k] = dict(rows=rows, telemetry=d["telemetry"][k])
        rows = challenge_rows(group)
        result = certify(rows, read(ROOT / "audit.json"))
        if json.loads(json.dumps(result["trace"])) != d["accounting"]["trace"]:
            raise ValueError("forecast drift")
        for i, (t, guess, actual) in enumerate(result["trace"]):
            if t and guess != actual:
                row = rows[i]
                mismatch = {
                    k: v
                    for k, v in row["prefix"][t - 1].items()
                    if v != row["prefix"][-1][k]
                }
                mismatches.append(
                    dict(
                        tag=tag,
                        offset=i,
                        t=t,
                        predicted=guess,
                        realized=actual,
                        changed=mismatch,
                    )
                )
        archives.append(rows)
    choice = fit(archives)
    scope = choice["scope"]
    books = [catalogue(rows, scope) for rows in archives]
    lookup = []
    for k in sorted(set.intersection(*(set(book) for book in books))):
        answers = set.union(*(book[k] for book in books))
        if len(answers) == 1:
            lookup.append([k, next(iter(answers))])
    return dict(**choice, lookup=lookup, mismatches=mismatches)


def digest():
    if b.seal() != read(ROOT / "lock.json"):
        raise ValueError("original protocol")
    paths = [ROOT / (k + ".json") for k in ("lock", "r", "p", "d", "reopened")] + [
        Path(__file__),
        ROOT.parent / "horizon_plants.py",
    ]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in paths
    }


def structural(rows):
    # After both absorptions all further differences are exactly zero.
    result = []
    for row in rows:
        for i, p in enumerate(row["prefix"][:-1], 1):
            if p["retired"] and p["blank_retired"]:
                guess = tuple(p[k] for k in TARGETS)
                if truth(row) != guess:
                    raise ValueError("absorption broken")
                result.append([i, guess])
                break
        else:
            result.append([None, None])
    return dict(
        trace=result,
        settled=sum(bool(t) for t, _ in result),
        lead=sum(len(r["prefix"]) - t for (t, _), r in zip(result, rows) if t),
    )


def confirm(cache):
    if digest() != read(ROOT / "second_lock.json"):
        raise ValueError("revision drift")
    cache.mkdir(parents=True, exist_ok=True)
    path = ROOT / "confirmation.json"
    known = read(path) if path.exists() else {}
    groups = [{}, {}]
    sources = {}
    timing = {}
    with patch.dict(b.R20, R), patch.dict(b.external.SMALL, R), patch.dict(
        b.tables.P, P
    ):
        for i, name in enumerate([*R, *P]):
            data, pin = b.acquire(
                name, cache, known.get("sources", {}).get(name, {}).get("sha")
            )
            seed = 20990122 + 100 * i
            local = b.without_tools(data, seed)
            full, t = b.replay(data, seed)
            if local != [[a, c, {k: w[k] for k in LOCAL}] for a, c, w in full]:
                raise ValueError("withdrawal failed")
            sources[name] = dict(
                sha=pin,
                shape=list(data[0].shape),
                trace=hash_of(full),
                local=hash_of(local),
            )
            timing[name] = known.get("telemetry", {}).get(name, t)
            for g, rows in zip(groups, [full, local]):
                g[name] = dict(rows=rows, telemetry=timing[name])
            (cache / (name + ".json")).write_text(
                json.dumps(dict(rows=full, telemetry=t))
            )
            print(name, sources[name]["shape"], flush=True)
    rows = challenge_rows(groups[0])
    revised = read(ROOT / "reopened.json")
    tests = {}
    for cost in (False, True):
        result = {
            name: b.compare(groups[i], bool(i), cost)
            for i, name in enumerate(["on", "off"])
        }
        result["fixed"] = {
            j: b.fixed(groups[0], j, False, cost)
            for j in ("random", "knn", "own", "both", "field4", "field0")
        }
        tests["work" if cost else "calls"] = result
    selected = [record(route, *programs()[0][1:]) for route in streams(groups[0])]
    put(
        path,
        dict(
            sources=sources,
            telemetry=timing,
            tests=tests,
            donors=sweep(groups[0]),
            accounting=b.challenge(groups[0], read(ROOT / "audit.json")),
            refit=certify(rows, revised),
            closed=structural(rows),
            selected_refit=certify(selected, revised),
            selected_closed=structural(selected),
        ),
    )


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        data = reopen(Path(sys.argv[2]))
        print(data["scope"], data["lookup"], data["sweep"][:3])
        put(ROOT / "reopened.json", data)
        put(ROOT / "second_lock.json", digest())
    else:
        confirm(Path(sys.argv[1]))
