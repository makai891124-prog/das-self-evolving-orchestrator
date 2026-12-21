"""Paid events only. No candidate labels or library advice."""

import sys, json
from pathlib import Path

if not (sys.flags.isolated and sys.flags.no_site):
    raise SystemExit("require -I -S")
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from proofloop.value.worker import check
from proofloop.observe.features import normalize, decide
from proofloop.summit.program import parse, run
from proofloop.value.core import choose, scale


def main():
    spec = json.loads(sys.stdin.readline())
    falsify = parse(spec["null"], "falsify")
    bid = parse(spec["bid"], "bid")
    if any(k in sys.modules for k in ["site", "sklearn", "numpy", "scipy", "torch"]):
        raise RuntimeError("isolation")
    sys.addaudithook(check)
    for line in sys.stdin:
        k, x, paid, q = json.loads(line)
        y = normalize(paid)
        if k == "bid":
            t = run(bid, y)
            if type(t) != int:
                raise ValueError("invalid bid")
            print(t, flush=True)
            continue
        if k == "previous":
            ans = choose("spread", x, scale(paid), q)
        else:
            if k == "null":
                old = y
                y = run(falsify, y)
                if sorted(y) != sorted(old):
                    raise ValueError("label corruption")
            if k == "blind":
                y = [0 for i in x]
            features = [[a // 10 for a in v] for v in x]
            queries = [[a // 10 for a in v] for v in q]
            ans = decide(
                spec["models"][k if type(k) == int else -1], features, y, queries
            )
        print(ans, flush=True)


if __name__ == "__main__":
    main()
