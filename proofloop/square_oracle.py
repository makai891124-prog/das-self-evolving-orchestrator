"""Small direct integer oracle, independent of the triangle parametrization."""
from math import isqrt
from subprocess import check_output
import sys


def direct(limit):
    total = peak = room = triples = hits = 0
    for c in range(1, limit+1):
        offsets = {c*c-v*v for v in range(1, c)
                   if isqrt(2*c*c-v*v)**2 == 2*c*c-v*v}
        total += len(offsets)
        peak = max(peak, len(offsets))
        for x in offsets:
            for y in offsets:
                if x < y and x+2*y < c*c:
                    room += 1
                    if x+y in offsets:
                        triples += 1
                        hits += int(x+2*y in offsets)
    return [limit, total, peak, room, triples, hits]


if __name__ == "__main__":
    for n in (1, 5, 65, 341, 1536, 3000):
        row = check_output([sys.argv[1], str(n)], text=True).splitlines()[-1]
        expected = direct(n)
        actual = list(map(int, row.split()[1::2]))
        if expected != actual:
            raise ValueError((expected, actual))
        print("agree", row)
