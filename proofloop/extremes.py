"""Replay the two extremal even inputs from the full k=20 scan."""
from contrast import TRAIN, HOLD, cases, counts, learn, replay, sieve, witness

if __name__ == "__main__":
    p = sieve(2**21 + 96)
    rule, edits, _ = learn("ijr0", (case for n in TRAIN for case in cases(n, p)), p)
    if len(edits) != 1:
        raise ValueError("expected one repair")
    for n in (1058738, 1642928):
        if n in (*TRAIN, *HOLD):
            raise ValueError("input reused")
        table = replay(n, rule, p)
        for k, val in enumerate(table):
            if val and not witness(n, val, (k//16)%16, k%16, k//256):
                raise ValueError("invalid prime witness")
        fixed = counts(table)
        old = counts(replay(n, "ijr0", p))
        if min(fixed.values()) != 8:
            raise ValueError("minimum disagrees with full scan")
        print(n, "minima", min(old.values()), min(fixed.values()),
              "old_flags", sum(v < 8 for v in old.values()),
              "tight", sum(v == 8 for v in fixed.values()))
