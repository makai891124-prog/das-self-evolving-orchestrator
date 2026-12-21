"""Audit proposed validation standards on finite count tables and fixed decisions."""

from .learn import *
from .refine import profile


@lru_cache(None)
def judges():
    cache = {**read(ROOT / "standards.json"), **read(ROOT / "refined.json")}
    initial = {
        k: decode(cache[k]["text"], "standard")
        for k, z in read(ROOT / "profiles.json").items()
        if "error" not in z["results"]
    }
    new = read(ROOT / "restart.json")
    initial.update(
        {
            k: decode(new[k]["text"], "promote")
            for k, z in read(ROOT / "revived.json").items()
            if "error" not in z
        }
    )
    return initial


def verdict(f, w, l, t, u, v, r):
    if f.name == "promote":
        return interpret(f, w, l, u, v)
    return interpret(f, w, l, t, u, v, r)


def ballots(z):
    return {k: verdict(f, *z[0], *z[1]) for k, f in judges().items()}


def test(f, n):
    failure = Counter()
    for w, l, u, v in product(range(n + 1), repeat=4):
        t, r = n - w - l, n - u - v
        if min(t, r) < 0:
            continue
        accept = verdict(f, w, l, t, u, v, r)
        inverse = verdict(f, l, w, t, v, u, r)
        failure.update(
            tables=1,
            yes=int(accept),
            opposite=int(accept and inverse),
            dominated=int(accept and w <= l and u <= v),
            both_better_rejected=int(not accept and w > l and u > v),
        )
    return failure


def study(cache):
    a, b = [read(cache / (k + "33.json")) for k in ("training", "corrected")]
    changed = Counter()
    for r, t in zip(a, b, strict=True):
        if r["outcomes"] != t["outcomes"]:
            changed.update(
                rows=1,
                flags=int(r["same"] != t["same"]),
                more=int(all(r["same"]) and not all(t["same"])),
            )
    learned = read(ROOT / "learning.json")
    ballot = {
        k: ballots(v["score"]) for k, v in learned["policy"].items() if k != "trials"
    }
    stress = {k: test(f, 6) for k, f in judges().items()}
    print(changed, ballot)
    put(ROOT / "diagnosis.json", dict(cache=changed, ballots=ballot, stress=stress))


if __name__ == "__main__":
    study(Path(sys.argv[1]))
