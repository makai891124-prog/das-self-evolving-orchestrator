"""Execute partial programs, return their failure cases and keep the actual proposals."""

from .lab import *


def attempt(fn, e, role):
    if role == "show" and call(fn, e) == []:
        return e, True
    return checked(fn, e, role), False


def evaluate(k, txt, role, bank, masks):
    try:
        fn = decode(txt, role)
        if role == "object":
            return score(fn, role, bank, masks)[0]
        c = Counter()
        bad = {}
        v = {}
        for e, n in bank.items():
            s, empty = attempt(fn, e, role)
            v[e] = s
            c["empty"] += empty * n
            c["distinct_outputs_on_inputs_changed"] += int(e != s) * n
            if empty:
                bad.setdefault("silent", list(e))
            if sum(s) > 0 >= sum(e):
                c["fabricated_gain"] += n
                bad.setdefault("example", [list(e), list(s)])
            if role == "vary":
                if (sum(e) > 0) != (sum(s) > 0):
                    c["change_in_majority"] += n
                if len(set(v.values())) <= 2:
                    bad.setdefault("collapse", [list(e), list(s)])
        c["different_outputs"] = len(set(v.values()))
        if role == "show" and v not in masks.values():
            masks[k] = v
        return dict(metrics=c, witness=bad)
    except Exception as exc:
        return dict(error=type(exc).__name__ + " " + str(exc)[:48])


def revise(live=False):
    book = {} if live else read(HOME / "rewrites.json")
    initial = read(HOME / "programs.json")
    masks = {}
    bank = corpus()
    runs = {}

    def test(role, k):
        txt = (book if k.startswith("r") else initial)[k]["text"]
        v = evaluate(k, txt, role, bank, masks)
        runs[k] = v
        return txt[:190], v

    prev = {role: [test(role, role + "0")] for role in ["show", "vary", "object"]}
    for i in range(4):
        for j, role in enumerate(prev):
            k = "r" + role + str(i)
            prior = str(prev[role][-2:])
            msg = (
                facts()
                + " "
                + SPECS[role]
                + " Prior tests on real 4-sign histories: "
                + prior
                + ". Empty selection makes the experiment fail and restores original data. Witnesses give actual failures. Avoid returning constants. Counterexamples should depend on E. Invent a different algorithm. Under five lines using Python integers, comparisons, len, sum, min, max, range, if, list comprehensions. No imports or floats."
            )
            txt = request(
                LIVE if live else None,
                book,
                k,
                msg,
                381203 + 4 * i + j,
                168,
                0.4 + i * 0.14,
            )
            result = test(role, k)
            prev[role].append(result)
            print(k, result[1], flush=True)
    put(HOME / "rewrites.json", book)
    put(HOME / "pressures.json", runs)


if __name__ == "__main__":
    revise(len(sys.argv) > 1)
