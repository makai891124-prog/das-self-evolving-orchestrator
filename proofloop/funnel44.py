"""Post-hoc accounting. Track exactly which alternatives changed, won, and were selected."""

from .retest44 import Q, ROOT, load, count, unpack, json, Counter


def report(rows, offers):
    from .reopen44.discover import project

    signals = []
    for r in rows:
        s = r["rank"]
        flags = [False] + [
            any(k < 0 and not h for k, h in zip(s, project(s, o["prog"])))
            for o in offers
        ]
        assert flags[r["a"]] == (r["hidden_gain"] > 0)
        good = [u > 0 and d > 0 for u, d in zip(r["reachable"], r["effect"])]
        signals.append((r, flags, good))
    return dict(
        n=len(rows),
        with_earlier_improvement=sum(min(x["rank"]) < 0 for x in rows),
        offered=sum(any(b) for x, b, c in signals),
        feasible=sum(any(y and z for y, z in zip(b, c)) for x, b, c in signals),
        requires_hiding_gain=sum(
            any(c) and all(not z or y for y, z in zip(b, c)) for x, b, c in signals
        ),
        chosen=sum(b[x["a"]] for x, b, c in signals),
        attempts=[
            dict(
                uses=sum(b[j] for x, b, c in signals),
                wins_both=sum(b[j] and c[j] for x, b, c in signals),
                vs_visible=count(x["effect"][j] for x, b, c in signals if b[j]),
                vs_old=count(x["reachable"][j] for x, b, c in signals if b[j]),
                selected=sum(x["a"] == j for x, b, c in signals),
            )
            for j in range(1, 5)
        ],
    )


def analyze():
    from .reopen44.discover import offers

    z, _ = unpack()
    return {
        str(m)
        + "_"
        + arm: report(
            [x[arm] for (t, k), rows in z.items() if k.endswith(str(m)) for x in rows],
            offers(),
        )
        for m in (0, 1)
        for arm in ("main", "bare")
    }


if __name__ == "__main__":
    data = analyze()
    p = ROOT / "funnel44.json"
    if not p.exists():
        p.write_bytes((json.dumps(data, indent=1) + "\n").encode())
    assert data == load(p)
    for k, s in data.items():
        print(k, {t: v for t, v in s.items() if t != "attempts"})
