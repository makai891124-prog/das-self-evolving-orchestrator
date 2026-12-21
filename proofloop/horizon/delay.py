"""All bijective cyclic donor assignments. Real paid amounts, no double allocation."""

from .events import *
from ..consequence.economy import charge


def sweep(group):
    sources = []
    donors = []
    for name, r in group.items():
        for i, j in zip(EARLY, LATE):
            row = r["rows"][i]
            a, b = resolve(row, JOBS[14], False)
            y = row[2][b][1][6]
            m = (
                0
                if a == b
                else charge(
                    LEGACY["repairs"]["r1_3"], y, PRICES[b] // 10000, PRICES[a] // 10000
                )
            )
            benefit = max(0, row[2][b][0][6] - row[2][a][0][m])
            switch = m > 0 and row[2][a][1][m] > y
            sources.append((m, benefit, switch))
            later = r["rows"][j]
            c, d = resolve(later, JOBS[14], False)
            donors.append((later[2][c][0], later[2][d][0]))
    report = []
    for h in range(len(donors)):
        spent = saved = missing = change = 0
        for i, (m, benefit, switch) in enumerate(sources):
            c, d = donors[(i + h) % len(donors)]
            path = c if switch else d
            spent += m
            saved += benefit
            missing += path[6 - m] - path[6]
            change += d[6] - path[6]
        report.append([spent, saved, missing, change, saved - missing + change])
    return report
