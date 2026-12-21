"""A rank frame still admitted a rule about arbitrary positions. Challenge it before transfer."""

from .learn import *


def permute(z, j):
    curr = z[:-1]
    if j == 0:
        t = curr[::-1]
    elif j == 1:
        t = curr[1:] + curr[:1]
    else:
        t = curr[:]
        Random(88700 + j).shuffle(t)
    return t + z[-1:]


def represent(fn, z):
    v = interpret(fn, z)
    if type(v) not in (bool, int):
        raise ValueError("scalar needed")
    return int(v)


def generate(live=False):
    history = histories()
    zs = [transform(ops()[0], v) for v in history]
    failed = read(ROOT32 / "policy.json")["selected"]["new"]["policy"]
    flips = sum(act(failed, v) != act(failed, permute(v, 0)) for v in history)
    hints = read(ROOT32 / "advice.json")["critic0"]["answer"]
    book = {} if live else read(ROOT32 / "roles.json")
    attempts = {}
    old = {}
    for i in range(5):
        k = "axis" + str(i)
        prompt = (
            "Write only def dimension(z): in Python. z contains 14 current measurements followed by one score from past experience. Higher means better. Each has already been converted to an integer rank in this combined list, ties share a value. Need an informative scalar integer to choose when to pay to recheck experience. Invent a new structural measurement. An automatically learned rule based on the sixth and first ranks failed transfer and changed "
            + str(flips)
            + " times when an unordered display was reversed. "
            + hints
            + " No imports, floats, /, keywords, lambda or randomness. Try to make a new distinction. Diagnostics "
            + str(list(attempts.values())[-2:])[-550:]
        )
        raw = request(
            LIVE if live else None, book, k, prompt, 77110 + i, 189, 0.15 + 0.13 * i
        )
        try:
            fn = decode(raw, "dimension")
            y = tuple(represent(fn, z) for z in zs)
            unstable = sum(
                any(represent(fn, permute(z, j)) != a for j in range(3))
                for z, a in zip(zs, y)
            )
            report = dict(classes=len(set(y)), drift=unstable, duplicate=old.get(y))
            old.setdefault(y, k)
        except Exception as e:
            report = dict(error=type(e).__name__ + " " + str(e)[:54])
        attempts[k] = dict(result=report, code=raw[:200])
        print(k, report, flush=True)
    put(ROOT32 / "roles.json", book)
    put(ROOT32 / "dimensions.json", dict(failed=flips, attempts=attempts))


if __name__ == "__main__":
    generate(len(sys.argv) > 1)
