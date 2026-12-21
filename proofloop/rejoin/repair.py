"""Change data presentation after repeated errors, keep adversaries and false claims."""

from .evolve import *


@lru_cache(None)
def first():
    d = read(HOME / "rounds.json")
    raw = read(HOME / "generations.json")
    return {
        k: (v["role"], decode(raw[k]["text"], v["role"]))
        for k, v in d.items()
        if "error" not in v["observation"]
    }


def mutate(fn, a):
    q = rankvec(a["queries"][0])
    x = interpret(fn, q)
    if (
        type(x) != list
        or len(x) != len(q)
        or any(type(v) != int or abs(v) > 1000 for v in x)
    ):
        raise ValueError("return bounded integer list of same length")
    return x


def test(fn, event):
    a, b, left = event
    if fn.name == "stop":
        return decide(fn, event)
    return decide(
        fn, [a[0], b[0], a[1], b[1], a[2], b[2], a[3], b[3], a[4], b[4], left]
    )


def examine(fn, rows):
    c = Counter(n=len(rows))
    witness = None
    for r in rows:
        for event in r["events"]:
            if test(fn, event):
                c.update(stop=1, wrong=int(bool(r["sign"])), saved=event[2])
                if r["sign"] and not witness:
                    a, b, t = event
                    witness = dict(
                        fields_equal=[x == y for x, y in zip(a, b)],
                        left=t,
                        intervention=r["kind"],
                    )
                break
    return dict(
        trials=len(rows),
        stops=c["stop"],
        mistakes=c["wrong"],
        saved=c["saved"],
        first_error=witness,
    )


def recover(cache, live=False):
    data = read(cache / "events_a.json")[::3]
    raw = read(HOME / "generations.json")
    original = read(HOME / "rounds.json")
    games = list(exercises(cache))
    f = policies()[0]
    tests = {k: fn for k, (role, fn) in first().items() if role == "stop"}
    errors = [examine(fn, data) for fn in tests.values()]
    book = {} if live else read(HOME / "mutations.json")
    log = {}
    for i in range(5):
        for j, (role, instruction) in enumerate(
            [
                (
                    "mutate",
                    "def mutate(q): q is one proposed query, a flat Python list of integers between -1000 and 1000 inclusive. Invent a DIFFERENT query as a list of integers with identical length and bounds to search for cases where two branches fool the shortcuts. No X or Y available. Try to beat the old solver. No imports, no other arguments, no randomness. Use at most four lines.",
                ),
                (
                    "finish",
                    "def finish(pointA,pointB,scoreA,scoreB,bestA,bestB,nextA,nextB,lastA,lastB,left): invent a Boolean shortcut to stop checking a diverged pair if you predict equal terminal best rewards. Each search retains one point (list) and score (int), best is the highest current-job reward, next is the next proposed list, last the most recent reward. The error report compares these five fields in that order. left is the remaining calls. History counts for retention but not for the current job. Both programs deterministically update the retained point when the new reward matches or exceeds the score. Use only comparisons and logic. Give one return statement. Make positive savings without false claims.",
                ),
            ]
        ):
            k = role + str(i)
            if j == 0:
                failures = [
                    v["observation"] for v in original.values() if v["role"] == "fork"
                ]
                hint = (
                    str(failures[-2:])
                    + " Recent results "
                    + str([v["result"] for v in log.values() if v["role"] == role][-2:])
                )
            else:
                hint = str(errors[-2:])
            prev = book.get(role + str(i - 1), {}).get("text", "")
            msg = (
                "Only Python "
                + instruction
                + " Evidence from execution "
                + hint
                + " Earlier source "
                + prev[:285]
                + " Try a different hypothesis. No floats or division. Preserve function signature."
            )
            src = request(
                LIVE if live else None,
                book,
                k,
                msg,
                85360 + 2 * i + j,
                215,
                0.16 + 0.14 * i,
            )
            try:
                fn = decode(src, role)
                if role == "mutate":
                    rows = [
                        pair(a, rollout(f, r, p, (0, mutate(fn, a))), k)
                        for tag, c, r, p, a in games
                    ]
                    result = dict(
                        changed=sum(bool(r["sign"]) for r in rows),
                        forks=sum(r["first"] < 4 for r in rows),
                        wins=sum(r["sign"] == 1 for r in rows),
                        broken={
                            key: examine(v, rows)["mistakes"]
                            for key, v in tests.items()
                        },
                    )
                    if result["forks"]:
                        data.extend(rows)
                else:
                    result = examine(fn, data)
                    tests[k] = fn
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:60])
            if role == "finish":
                errors.append(result)
            log[k] = dict(role=role, result=result)
            print(k, result, flush=True)
    put(HOME / "mutations.json", book)
    put(HOME / "repairs.json", log)


if __name__ == "__main__":
    recover(Path(sys.argv[1]), len(sys.argv) > 2)
