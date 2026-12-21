"""Release every original orthogonal edge. The last square is unrestricted."""

from .packing import *
from itertools import product
from incidence.corners import ID, scan
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
from proofloop.observe.journal import put
import sys, json, time

HERE = Path(__file__).resolve().parent
URL = "https://users.monash.edu.au/~iwanless/data/MOLS/neartripleMOLS10.txt"
PIN = "04db7b4b17a2321b754b694b6b3f894dd5181808a4580dbd6b3a42587dfb488a"


def normalize(q):
    return tuple(q.index(s) for s in q)


def seed(path):
    if not path.exists():
        for attempt in range(4):
            try:
                raw = urlopen(URL, timeout=35).read()
                if sha256(raw).hexdigest() != PIN:
                    raise ValueError("source mismatch")
                path.write_bytes(raw)
                break
            except OSError:
                if attempt == 3:
                    raise
                time.sleep(attempt + 2)
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("unverified")
    section = raw.decode("ascii").splitlines()
    qs = tuple(
        normalize(tuple(ord(y) - 97 for x in section[i : i + 10] for y in x))
        for i in (1, 12, 23)
    )
    if check(qs) != 10 or score(qs) != 291:
        raise ValueError("seed")
    return qs


def trades(q):
    # Swap two values of any one coordinate on a union of cycle components.
    # Objects are triples (row, column, symbol). The remaining two coordinates
    # form two perfect matchings. Components can be exchanged independently.
    cells = [(i // 10, i % 10, x) for i, x in enumerate(q)]
    yield q
    for axis in range(3):
        for a, b in combinations(ID, 2):
            J = [i for i, c in enumerate(cells) if c[axis] in (a, b)]
            group = []
            while J:
                seen = {J.pop()}
                while True:
                    close = {
                        i
                        for i in J
                        if any(
                            cells[i][t] == cells[j][t]
                            for j in seen
                            for t in range(3)
                            if t != axis
                        )
                    }
                    if not close:
                        break
                    seen.update(close)
                    J = [i for i in J if i not in seen]
                group.append(seen)
            for mask in range(1, 1 << len(group)):
                z = list(q)
                for j, g in enumerate(group):
                    if mask >> j & 1:
                        for i in g:
                            w = list(cells[i])
                            w[axis] = a + b - w[axis]
                            z[10 * w[0] + w[1]] = w[2]
                yield normalize(tuple(z))


def bundles(s):
    q = list(dict.fromkeys(trades(s)))
    if any(check([g] * 3) != 10 for g in q):
        raise ValueError("non Latin")
    return q
