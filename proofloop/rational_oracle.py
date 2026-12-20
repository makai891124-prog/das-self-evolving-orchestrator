"""Independent small bounds for the two-denominator search.

Start from v²+u²=2c² rather than primitive triangle parameters. Deduplicate
rational offsets and use the reduced root denominators to measure coverage.
"""
from fractions import Fraction
from math import isqrt, lcm
from subprocess import check_output
import sys


def square(q):
    return (q >= 0 and isqrt(q.numerator)**2 == q.numerator
            and isqrt(q.denominator)**2 == q.denominator)


def oracle(limit):
    offsets = {}
    for c in range(1, limit+1):
        for v in range(1, c):
            w = 2*c*c-v*v
            u = isqrt(w)
            if u*u == w:
                z = 1-Fraction(v, c)**2
                offsets[z] = lcm(Fraction(v,c).denominator, Fraction(u,c).denominator)
    ordered = sorted(offsets)
    total = beyond = largest = triples = hits = 0
    for i, x in enumerate(ordered):
        for y in ordered[i+1:]:
            if x+2*y >= 1:
                break
            total += 1
            c = lcm(offsets[x],offsets[y])
            beyond += int(c > 10000000)
            largest = max(largest,c)
            if square(1+x+y) and square(1-x-y):
                triples += 1
                hits += int(square(1+x+2*y) and square(1-x-2*y))
    return [limit,len(ordered),total,beyond,largest,triples,hits]


if __name__ == "__main__":
    for n in (5, 125, 1500, 3000):
        line = check_output([sys.argv[1],str(n)],text=True).splitlines()[-1]
        expected = oracle(n)
        actual = list(map(int,line.split()[1::2]))
        if expected != actual:
            raise ValueError((expected, actual))
        print("agree",line)
