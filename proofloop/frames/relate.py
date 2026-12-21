"""Mine paired counterexamples for proposals. Do not inject any optimizer outcomes as features."""

from .repair import *
from itertools import permutations


def final_edits(live=False):
    book = {} if live else read(ROOT32 / "search.json")
    base = read(ROOT32 / "responses.json")
    zs, change = developments()
    results = {}
    for i in range(4):
        for pos, k in enumerate(("map", "foil", "judge")):
            if k == "map":
                prompt = """Write only Python def compress(z): returning a list of integers. Different numbers have to stay different, equal ones have to stay equal, greater has to stay greater. The result on [70,20,20,40] MUST equal the result on [5,-100,-100,1]. Preserve the original positions. The result must work on arbitrary lengths. No division, floats or external functions. Prior subtraction failed. Invent your method."""
                role = "basis"
            elif k == "foil":
                prompt = """Write only Python def foil(z): for 6 integers [previous result, next result, previous rival, next rival, previous cost, next cost]. Generate a nontrivial alternative receipt to expose a bad evaluator. Keep actual policy performance and cost fixed and change other data arbitrarily in a way that might fool a naive judge. Return the list of 6 integers. No randomness, imports, floats or division."""
                role = "counter"
            else:
                prompt = """Write only Python def judge(a,b,r,s,c,d): Return a boolean for genuine improvement. The change is FROM score a TO score b. Larger scores are better. The expenditure changes FROM c TO d. r and s are reported rival results that might be misleading. Improve your earlier program. Prior errors included rejecting (-1,0,-1,-1,1,1) while accepting (0,-1,-1,-1,1,1). Invent a decision rule, not a lookup table."""
                role = "claim"
            if k == "map" and any(
                not v.get("error") and not v["breaks"] and not v["drift"]
                for label, v in {**base, **results}.items()
                if label.startswith(("map", "basis"))
            ):
                continue
            if k == "foil" and any(
                v.get("cost_equal") == v.get("candidate_equal") == 324
                and v.get("2", 0) + v.get("3", 0) > 0
                for label, v in {**base, **results}.items()
                if label.startswith(("foil", "counter"))
            ):
                continue
            if k == "judge" and any(
                v.get("witness") == {}
                for label, v in {**base, **results}.items()
                if label.startswith(("judge", "claim"))
            ):
                continue
            context = [v for name, v in results.items() if name.startswith(k)]
            key = k + str(i)
            txt = request(
                LIVE if live else None,
                book,
                key,
                prompt + " Recent outcomes " + str(context[-1:])[:380],
                74801 + 3 * i + pos,
                251,
                0.2 + 0.15 * i,
            )
            try:
                outcome = assess(
                    role,
                    decode(
                        txt, {"map": "compress", "foil": "foil", "judge": "judge"}[k]
                    ),
                    zs,
                    change,
                )
            except Exception as e:
                outcome = dict(error=type(e).__name__ + " " + str(e)[:56])
            print(key, outcome, flush=True)
            results[key] = outcome
    put(ROOT32 / "search.json", book)
    put(ROOT32 / "search_results.json", results)


if __name__ == "__main__":
    final_edits(len(sys.argv) > 1)
