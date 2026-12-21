"""Return concrete failing traces to the author. No user-written substitute corruption."""

from .recover import *


def challenge(folder=None):
    book = read(ROOT31 / "retry.json")
    programs = read(ROOT31 / "recovery.json")["programs"]
    attempts = [book[k]["text"] for k, a in programs.items() if a["role"] == "counter"]
    rr = rows()
    saved = {} if folder else read(ROOT31 / "challenge.json")
    results = {}
    for i in range(5):
        msg = (
            INPUT
            + "\nInvent a negative control for testing the old record. Write only def counter(X,Y,u,s): returning (altered_u, altered_s). The first MUST be a list of exactly len(u) integers between -1000 and 1000. Second must be an integer between -1000000 and 1000000. Empty vector, floats, /, methods, random, imports and external variables are invalid. Choose what property to challenge. Prior broken programs "
            + str(attempts[-2:])
            + "\nOutcomes "
            + str(results)[-545:]
            + "\nCorrect the failures and try to falsify a different dependence."
        )
        k = f"probe{i}"
        raw = request(folder, saved, k, msg, 37101 + i, 201, 0.24 + i * 0.12)
        attempts.append(raw)
        try:
            f = decode(raw, "counter")
            result = evaluate_probe(f, rr)
            total = Counter()
            for row in rr:
                X, Y, u, s = row["x"]
                h = interpret(f, X, Y, u, s)
                for a in ["job02", "next11"]:
                    g = decode(
                        (book if a in book else read(ROOT31 / "proposals.json"))[a][
                            "text"
                        ],
                        "decide",
                    )
                    total[a] += int(
                        checked(g, row["x"], "decide")
                        != checked(g, [X, Y, *h], "decide")
                    )
            result["decision_flips"] = total
        except Exception as e:
            result = dict(error=type(e).__name__ + " " + str(e)[:68])
        results[k] = result
        print(k, result, flush=True)
    put(ROOT31 / "challenge.json", saved)
    put(ROOT31 / "challenges.json", results)


if __name__ == "__main__":
    challenge(GPU if len(sys.argv) > 1 else None)
