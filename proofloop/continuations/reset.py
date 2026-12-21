"""Drop uninformative demonstrations when the whole population collapses."""

from .refine import *


def reset(live=False):
    old = read(ROOT / "profiles.json")
    if any(0 < t["results"].get("44", {}).get("yes", 0) < 225 for t in old.values()):
        raise ValueError("no collapse")
    book = {} if live else read(ROOT / "restart.json")
    results = {}
    for i in range(4):
        key = "reset" + str(i)
        msg = "You are reviewing a proposed new solver compared to the previous solver. A win is a trial in which the new solver did better. A loss is a trial where the new solver did worse. Write a short Python function def promote(winsBefore,lossesBefore,winsAfter,lossesAfter): returning True if the evidence justifies replacing the previous solver, False otherwise. Before and After refer to environments before and after a distribution shift. Choose your own validation principle. Use only integer comparisons or arithmetic without division. Only output the function."
        src = request(
            LIVE if live else None, book, key, msg, 84130 + i, 156, 0.21 + 0.17 * i
        )
        try:
            f = decode(src, "promote")
            values = [
                interpret(f, w, l, u, v)
                for w, l, u, v in product(range(5), repeat=4)
                if w + l <= 4 and u + v <= 4
            ]
            if not all(type(z) == bool for z in values):
                raise ValueError("boolean required")
            res = dict(yes=sum(values), size=len(values))
        except Exception as e:
            res = dict(error=type(e).__name__ + " " + str(e)[:54])
        results[key] = res
        print(key, res, flush=True)
    put(ROOT / "restart.json", book)
    put(ROOT / "revived.json", results)


if __name__ == "__main__":
    reset(len(sys.argv) > 1)
