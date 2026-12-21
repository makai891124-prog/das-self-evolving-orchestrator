"""Use the interpreter rejection receipts to request bounded repairs."""

from .challenge import *


def repair(cache, live=False):
    history = read(ROOT / "proposals.json")
    previous = read(ROOT / "revisions.json")
    data = read(cache / "training33.json")
    rows = [r for r in data if r["edit"] == next(iter(drafts()[0]))]
    trials = [payoffs(rows, [a] * len(rows)) for a in range(4)]
    book = {} if live else read(ROOT / "retry.json")
    log = {}
    for i in range(3):
        for j, role in enumerate(["choose", "admit"]):
            k = role + "Repair" + str(i)
            old = next(a for a in reversed([*previous, *log]) if a.startswith(role))
            spec = (
                SPEC
                + " Return an integer 0 forget, 1 reuse, 2 verify past point or 3 local search. Seek high scores."
                if j == 0
                else " z has exactly two rows. z[0] is stable and z[1] changed. Each row is a flat list of three INTEGERS [wins,losses,ties] versus a fixed reference. You invent the boolean standard of improvement."
            )
            msg = (
                "Output only a corrected Python function with identical signature, at most 6 lines. "
                + spec
                + " Prior source: "
                + (book if old in book else history)[old]["text"]
                + " Execution feedback: "
                + str((log if old in log else previous)[old]["results"])
                + " Only integer comparisons, addition, multiplication, subtraction, indexing, max, min, len, if, return. No division of any kind. No sum. No floats. No imports. Do not hardcode observed results."
            )
            txt = request(
                LIVE if live else None,
                book,
                k,
                msg,
                83119 + 2 * i + j,
                190,
                0.2 + 0.15 * i,
            )
            try:
                fn = decode(txt, role)
                if j == 0:
                    actions = [action(fn, r["x"]) for r in rows]
                    score = payoffs(rows, actions)
                    trials.append(score)
                    res = dict(usage=dict(Counter(actions)), comparison=score)
                else:
                    res = dict(
                        accept=[accepts(fn, z) for z in trials], observed=len(trials)
                    )
            except Exception as e:
                res = dict(error=type(e).__name__ + " " + str(e)[:54])
            log[k] = dict(role=role, results=res)
            print(k, res, flush=True)
    put(ROOT / "retry.json", book)
    put(ROOT / "repairs.json", log)


if __name__ == "__main__":
    repair(Path(sys.argv[1]), len(sys.argv) > 2)
