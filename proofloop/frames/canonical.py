"""Recover a reproducible presentation while preserving the content of the input."""

from .roles import *


def displays(live=False):
    zs = [transform(ops()[0], z) for z in histories()]
    book = {} if live else read(ROOT32 / "display.json")
    results = {}
    for i in range(4):
        prompt = (
            "Write Python only def display(z): an integer list of 14 current readings in arbitrary order followed by a historical reading. Return all 15 values. The final item must stay last and the rest must represent the same bag including repetitions. Any permutation of the current readings must give the exact same output list. Find a simple way. No imports, keyword arguments or randomness. Our 5 attempts at an invariant measurement changed on 426 cases out of 448. Results "
            + str(results)[-370:]
        )
        k = "display" + str(i)
        txt = request(
            LIVE if live else None, book, k, prompt, 78120 + i, 155, 0.18 + 0.13 * i
        )
        try:
            fn = decode(txt, "display")
            v = [transform(fn, z) for z in zs]
            breaks = sum(
                Counter(z) != Counter(a) or z[-1] != a[-1] for z, a in zip(zs, v)
            )
            flips = sum(
                any(transform(fn, permute(z, j)) != a for j in range(3))
                for z, a in zip(zs, v)
            )
            result = dict(breaks=breaks, flips=flips)
        except Exception as e:
            result = dict(error=type(e).__name__ + " " + str(e)[:50])
        results[k] = result
        print(k, result, flush=True)
        if result == dict(breaks=0, flips=0):
            break
    put(ROOT32 / "display.json", book)
    put(ROOT32 / "display_test.json", results)


if __name__ == "__main__":
    displays(len(sys.argv) > 1)
