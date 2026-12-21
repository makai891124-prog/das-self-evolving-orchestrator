"""Dimension-only erratum to the frozen v33 bit panel.

The IOH 0.4.2 constructor rejects nonsquares for 21 and 23. Use the next
square on those two functions only. The failed run stopped before reporting
any bit panel. All earlier outputs and the initial seal remain unchanged.
"""
from math import isqrt
from .continuations import blind as b


def dimension(fid, n):
    return (isqrt(n - 1) + 1) ** 2 if fid in (21, 23) else n


def repeat(cache):
    bits = b.rt.Bits

    def corrected(fid, n, ins):
        return bits(fid, dimension(fid, n), ins)

    with b.override.object(b.rt, "Bits", corrected):
        b.panel("bits", cache)


if __name__ == "__main__":
    repeat(b.Path(b.sys.argv[1]))
