"""Reproduce the finite mate graph. Each vertex uses top-row labels.
Edges incident only to the open frontier have not been enumerated.
"""

from .transversal import expand, bits, transversals
from .symbol_cover import score
from collections import Counter
from pathlib import Path
import sys, json


def validate(g, depth):
    qs = g["squares"]
    profiles = g["profile"]
    if len(set(qs)) != len(qs):
        raise ValueError("repeated vertex")
    edges = set()
    parent = list(range(len(qs)))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    cycles = 0
    for i, item in enumerate(profiles):
        for j in item["adjacent"]:
            if j < len(profiles) and i not in profiles[j]["adjacent"]:
                raise ValueError("asymmetric resolution")
            edge = tuple(sorted((i, j)))
            if edge in edges:
                continue
            edges.add(edge)
            if root(i) == root(j):
                cycles += 1
            else:
                parent[root(i)] = root(j)
    parts=Counter(root(i) for i in range(len(qs)))
    frontier=Counter(root(i) for i in range(len(profiles),len(qs)))
    return dict(
        closed=len(profiles),
        boundary=len(qs) - len(profiles),
        edges=len(edges),
        components=sorted((n,frontier[k]) for k,n in parts.items()),
        cycles=cycles,
        degree=Counter(item["resolutions"] for item in profiles),
        compatible=sum(z["compatible"] for z in profiles),
        transversals=sum(z["lines"] for z in profiles),
    )


def compute(output):
    hints = json.loads(Path(__file__).with_name("fibres.json").read_bytes())
    seeds = [tuple(map(int, x)) for x in hints["seeds"]]
    if [
        score([seeds[j] for j in triple])
        for triple in [(0, 1, 2), (0, 1, 3), (4, 1, 3)]
    ] != [269, 269, 267]:
        raise ValueError("roots")
    used = set()
    for line in hints["packing"]:
        if (
            len(line) != 10
            or used.intersection(line)
            or any(
                {f(p) for p in line} != set(range(10))
                for f in [lambda x: x // 10, lambda x: x % 10, lambda x: seeds[1][x]]
            )
        ):
            raise ValueError("witness")
        used.update(line)
    if len(used) != 80:
        raise ValueError("wrong packing")
    qs, r = expand(seeds, hints["depth"])
    g = dict(squares=qs, profile=r)
    summary = validate(g, hints["depth"])
    if (
        summary["closed"],
        summary["boundary"],
        summary["edges"],
        summary["cycles"],
        summary["compatible"],
        r[1]["resolutions"],
    ) != (509, 148, 652, 0, 0, 0):
        raise ValueError("enumeration changed")
    output.write_text(json.dumps(g))
    print(summary, flush=True)


if __name__ == "__main__":
    compute(Path(sys.argv[1]))
