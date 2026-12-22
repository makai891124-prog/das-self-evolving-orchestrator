"""Post-trial attribution. Keep query costs, measured actions and missed options separate."""

from . import review47 as a, retest47 as b
from .review47 import count, net, duel, ROOT, load, ARMS
import json


def analyze(rows):
    # On the common-prefix tree, each actual departure is either early
    # (no response could be consulted), or late, never both.
    early = []
    late = []
    reached = []
    events = []
    rescue = []
    for z, r in rows:
        ids = r["id"]
        i = ids["built"]
        w = int(r["win"], 16)
        e = duel(w, 1, 0)
        l = duel(w, 2, 0)
        if i == 1:
            early.append(e)
        if i == 2:
            late.append(l)
        if i != 1 and "2" in r["sig"]:
            reached.append((i == 2, l))
            u = r["sig"]["2"]
            assert (u[295] * u[307] > 7) == (i == 2)
            if l:
                events.append([z, u[295], u[307], i, l])
        if i == 1 and l > e:
            rescue.append([z, e, l])
        assert r["delta"]["old"] == ((e if i == 1 else 0) + (l if i == 2 else 0))
        assert r["delta"]["mask1"] == r["delta"]["mask2"] == (l if i == 2 else 0)
    total = count(r["delta"]["old"] for _, r in rows)
    assert net(total) == sum(early) + sum(late)
    return dict(
        n=len(rows),
        total=total,
        early=count(early),
        late=count(late),
        opportunities=count(y for take, y in reached),
        declined=count(y for take, y in reached if not take),
        events=events,
        early_better_late_available=rescue,
    )


def run():
    t, _ = b.unpack()
    out = {}
    for arm in ARMS:
        for f in "01":
            data = [
                ([tag, k, z["i"], z["j"]], z[arm])
                for (tag, k), group in t.items()
                if k[-1] == f
                for z in group
            ]
            out[arm + f] = dict(
                total=analyze(data),
                batches=[
                    analyze([(z, r) for z, r in data if z[1][0] == k]) for k in "01"
                ],
            )
    rows, _ = a.unpack()
    lost = []
    for (t, k), group in rows.items():
        if k[-1] == "1":
            continue
        for z in group:
            r = z["main"]
            y = r["y"]
            if r["id"]["real"] >= 3 and max(y[:3]) > max(y[3:6]):
                assert y[1] == 1 and not r["hits"][4]
                lost.append([[t, k, z["i"], z["j"]], y[:6], r["id"]["real"]])
    out["first_trial_losses"] = lost
    return out


if __name__ == "__main__":
    data = run()
    p = ROOT / "credit47.json"
    if not p.exists():
        p.write_bytes((json.dumps(data, indent=1, sort_keys=True) + "\n").encode())
    assert data == load(p)
    print("CREDIT47", data["first_trial_losses"])
    for z in data["main0"]["batches"]:
        print({k: v for k, v in z.items() if k != "events"})
