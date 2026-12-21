"""Find insensitive judges through finite enumeration. No target verdicts."""

from .principles import *


def profile(f):
    out = {}
    for n, m in [(4, 4), (3, 4), (4, 3)]:
        accepted = []
        for a, b, c, d in product(
            range(n + 1), range(n + 1), range(m + 1), range(m + 1)
        ):
            if a + b > n or c + d > m:
                continue
            args = (a, b, n - a - b, c, d, m - c - d)
            v = interpret(f, *args)
            if type(v) != bool:
                raise ValueError("bool required")
            if v:
                accepted.append(args)
        out[str(n) + str(m)] = dict(yes=len(accepted), first=accepted[:1])
    return out


def refine(live=False):
    generated = read(ROOT / "standards.json")
    log = {}
    for k, t in generated.items():
        log[k] = dict(role="standard", results=profile(decode(t["text"], "standard")))
    book = {} if live else read(ROOT / "refined.json")
    for i in range(5):
        last = list(log)[-1]
        k = "judge" + str(i)
        prompt = (
            "Only Python code def standard(w,l,t,u,v,r): and one return expression. Invent a rule to accept a change based on its performance. All inputs integer. w wins, l losses, t ties against the same incumbent on stable trials. u wins, v losses, r ties on changed trials. Both batches always have identical numbers of trials. Prior rules: "
            + str(
                [
                    (generated if a in generated else book)[a]["text"]
                    for a in list(log)[-2:]
                ]
            )
            + " For each rule we enumerated all 225 outcomes of two equal batches of 4 tests. Acceptance counts: "
            + str([z["results"].get("44", {}).get("yes") for z in log.values()])
            + ". A constant decision has no discriminatory power. Diagnose and improve; choose when success is meaningful yourself. Use comparisons, and, or, +, -, * only. No division or floats."
        )
        src = request(
            LIVE if live else None, book, k, prompt, 83770 + i, 130, 0.19 + 0.12 * i
        )
        try:
            res = profile(decode(src, "standard"))
        except Exception as e:
            res = dict(error=type(e).__name__ + " " + str(e)[:54])
        log[k] = dict(role="standard", results=res)
        print(k, res, flush=True)
    put(ROOT / "refined.json", book)
    put(ROOT / "profiles.json", log)


if __name__ == "__main__":
    refine(len(sys.argv) > 1)
