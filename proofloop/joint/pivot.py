"""Identify collapse to a single behavior. Ask for alternatives conditional on receipts."""

import ast
from .workshop import *


def rewrite(live=False):
    original = read(ROOT / "programs.json")
    log = read(ROOT / "cycles.json")
    seen = {str(v) for k, v in log.items() if k.startswith("move") and "error" not in v}
    flaws = [str(v) for k, v in log.items() if k.startswith("observe") and "error" in v]
    catalog = list(development())
    code = {} if live else read(ROOT / "pivot.json")
    data = {}
    for j in range(5):
        for role in ["edit", "measure"]:
            name = role + str(j)
            last = [
                (code[n]["text"][:185], v)
                for n, v in data.items()
                if n.startswith(role)
            ][-2:]
            if role == "edit":
                spec = f"def move(b,u,v,r,t): b best, u another elite, v latest, r fresh random vector are equally sized integer lists in [-1000,1000]. t query index from zero. Return one integer list of same size. Six attempts found only {len(seen)} distinct successful result summaries. Earlier formula {original['move0']['text'][:195]} got {log['move0']}. Repeated points fall back to random. Find a structurally different proposal, exploiting information about successful points. Think about changing few entries or using conditional selection. Some inputs are binary after sign thresholding. Reward net wins, gain over frozen feedback, low fallback and wins vs random continuation."
            else:
                spec = f"def observe(Y): Generate a new decision signal to choose between restart and improving the current solution. Y is a list of 12 to 36 ranks in query order, 0 best. Return 1 to 5 integers bounded in absolute value by 100 even in the worst case. {len(flaws)} failures. Failed example {original['observe0']['text'][:155]} may overflow or be constant. Invent useful bounded features."
            msg = (
                spec
                + " Progress so far: "
                + str(last)
                + ". Output Python only, no ** or /, use integer + - * // % abs min max len sum, range, list comprehensions, comparisons and conditionals. No .index or random functions. Under 5 lines."
            )
            txt = request(
                RECEIPTS if live else None,
                code,
                name,
                msg,
                393070 + 2 * j + int(role == "edit"),
                172,
                0.22 + j * 0.14,
            )
            try:
                if role == "edit":
                    result = probe(decode(txt, "move"), catalog)
                else:
                    fn = decode(txt, "observe")
                    vals = [feature(fn, s[1]) for r, s, z in catalog]
                    result = dict(distinct=len(set(vals)), first=vals[0])
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:62])
            data[name] = result
            print(name, result, flush=True)
    put(ROOT / "pivot.json", code)
    put(ROOT / "revision.json", data)


if __name__ == "__main__":
    rewrite(len(sys.argv) > 1)
