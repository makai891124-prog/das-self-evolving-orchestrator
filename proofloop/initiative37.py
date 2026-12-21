"""Secondary, bounded option discovery. Decisions are generated conditional on receipts, not on a schedule."""

from .options.blind import *
from .options.forge import development

GO = SRC / "initiative37.json"
TRACE = SRC / "decisions37.json"
LIVE_EXT = LIVE37.parent / "initiative-v37"


def choices37(cache, live=False):
    book = {} if live else read(GO)
    if live:
        LIVE_EXT.mkdir(exist_ok=True, parents=True)
    rows = list(development(cache))
    law = decode(read(ROOT37 / "repairs.json")["law4"]["text"], "keep")
    log = {}
    for i, tag in enumerate(TAGS):
        trials = [r for r in rows if r[0] == tag]
        base = [r[2] for r in trials]
        assert len(base) == 24
        active = [("base", None), ("abs", "legacy")]
        tests = []
        attempts = []
        best = base
        champion = ["base", 0]

        def measure(k, fn, delay):
            nonlocal best, champion
            result = [run(*args, fn, delay)[0] for _, args, _ in trials]
            scored = v34.old.count(diff(x, y) for x, y in zip(result, base))
            paired = v34.old.count(diff(x, y) for x, y in zip(result, best))
            promote = accept(law, [paired[0]], [paired[1]])
            tests.append([k, int(delay), scored, paired, promote])
            if promote:
                best = result
                champion = [k, int(delay)]

        def ask(name, p, cap, temp):
            return request(
                LIVE_EXT if live else None,
                book,
                name + str(i) + "_" + str(j),
                p,
                372000 + 20 * i + 2 * j + int(name == "invent"),
                cap,
                temp,
            )

        measure("abs", "legacy", False)
        delayed = False
        created = False
        for j in range(3):
            permitted = [0] + ([] if delayed else [1]) + ([] if created else [2])
            if permitted == [0]:
                break
            evidence = (
                "Anonymous family of 24 paired search jobs, lower objective is better. Each method has 18 calls. A move replaces query 15 immediately or query 16 after one more paid observation. abs is absolute value of the proposal. [method, delayed, wins/losses/ties vs default, wins/losses/ties vs incumbent, retained]: "
                + str(tests)
                + ". Current champion: "
                + str(champion)
                + ". "
            )
            msg = (
                evidence
                + "Decide whether further investment is worthwhile. Costs matter. 0 means stop and retain the champion. 1 means buy a test of delaying the intervention, 432 additional evaluations per alternative. 2 means spend a local model call to invent and evaluate a new move, at least 432 evaluations. Prefer useful improvement over mere differences. Return only a JSON array with one integer from "
                + str(permitted)
                + "."
            )
            txt = ask("decide", msg, 38, 0.2)
            try:
                v = json.loads(
                    txt.strip().removeprefix("```json").replace("```", "").strip()
                )
                if (
                    type(v) != list
                    or len(v) != 1
                    or type(v[0]) != int
                    or v[0] not in permitted
                ):
                    raise ValueError()
            except ValueError:
                attempts.append("invalid")
                break
            op = v[0]
            attempts.append(op)
            if op == 0:
                break
            if op == 1:
                delayed = True
                for k, fn in active[1:]:
                    measure(k, fn, True)
            if op == 2:
                created = True
                key = "invent" + str(i) + "_" + str(j)
                src = ask(
                    "invent",
                    evidence
                    + "Write only def move(q,u,v): return a fresh vector using q (proposal), u (best), v (current), equal length integer lists in [-1000,1000]. Return one integer list of same length. Caller clips. Use list comprehensions, comparisons, len, sum, range, abs, min, max, integer arithmetic. No imports, no division, no floats. Under 4 lines.",
                    155,
                    0.48,
                )
                try:
                    fn = decode(src, "move")
                    measure(key, fn, False)
                    if delayed:
                        measure(key, fn, True)
                    active.append((key, fn))
                except Exception as e:
                    attempts.append(type(e).__name__)
        log[tag] = dict(
            actions=attempts,
            tests=tests,
            winner=champion,
            completed_arm_calls=432 * len(tests),
        )
        print(tag, log[tag], flush=True)
    put(GO, book)
    put(TRACE, log)


if __name__ == "__main__":
    choices37(Path(sys.argv[1]), len(sys.argv) > 2)
