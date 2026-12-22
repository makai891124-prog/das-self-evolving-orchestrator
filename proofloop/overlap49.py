"""Post-hoc overlap of opportunities on the SAME targets, not the same inputs."""

from pathlib import Path
from collections import Counter
from itertools import permutations
import json

ROOT = Path(__file__).parent


def read(p):
    return json.loads(p.read_bytes())


def compare(a, b):
    return (a < b) - (b < a)


def evaluate(z, phase, mode):
    y = z["scores"]
    m = z["moves"]
    if phase == "reopen49":
        a = z["actual"][0]
        assert a == int(z["x"][11] <= 0)
        return m[0] != m[1], y[0] != y[1], compare(y[a], y[1 - a]), z["obs"][0]
    if mode == "chosen":
        a, l, r, rev, skip, _ = z["actual"]
        assert (a, rev) in ((l, r), (r, l))
        return m[l] != m[r], y[l] != y[r], compare(y[a], y[rev]), z["obs"][0]
    # Keep the auxiliary ordering and signal fixed. Set preparation code to
    # the read baseline or the learned farthest proposal.
    code = 0 if mode == "reset" else 3
    ids = [t[1] for t in z["order"][4 * code : 4 * code + 4]]
    walk = []
    for t in list(permutations(range(4)))[3]:
        if all(ids[u] != ids[t] for u in walk):
            walk.append(t)
    if len(walk) < 3:
        if code == 3:
            assert z["actual"][-1] == 96
        return False, False, 0, None
    probe, u, v = walk[:3]
    j = 4 * code + probe
    l, r = 8 * j + 4 + u, 8 * j + 4 + v
    assert m[l] != m[r]
    selected, reverse = (r, l) if z["obs"][j][2] <= 31 else (l, r)
    if code == 3:
        assert selected == z["actual"][-1]
    return True, y[l] != y[r], compare(y[selected], y[reverse]), z["obs"][j]


def overlap(rows):
    def support(idx):
        return [
            sum((a[idx], b[idx]) == (x, y) for _, a, b in rows)
            for x, y in [(1, 1), (1, 0), (0, 1), (0, 0)]
        ]

    joint = [z for z in rows if z[1][1] and z[2][1]]
    return dict(
        n=len(rows),
        available=support(0),
        effective=support(1),
        common_success=sum(a[2] == b[2] == 1 for _, a, b in joint),
        same_probe_summary=sum(a[3] == b[3] for _, a, b in joint),
        winner_flips=[name for name, a, b in joint if a[2] * b[2] < 0],
        joint_targets=[name for name, _, _ in joint],
    )


def run():
    result = {}
    for home in ("retain49", "reopen49"):
        entries = []
        for file in sorted((ROOT / home).glob("*[01].json")):
            for k, group in read(file).items():
                for row in group:
                    labels = []
                    for i, arm in enumerate(("main", "cut", "bare")):
                        h, t, key, a, b, s = row[arm]["id"]
                        assert k == key and t + key[0] == file.stem and s == i
                        labels.append([t, key, a, b])
                    assert labels[0] == labels[1] == labels[2]
                    entries.append((labels[0], row))
        for mirror in (0, 1):
            selected = [
                (name, row) for name, row in entries if int(name[1][-1]) == mirror
            ]
            assert len({tuple(t) for t, _ in selected}) == len(selected)
            for arm in ("cut", "bare"):
                results = {}
                result[f"{home}-{mirror}-{arm}"] = results
                data = {}
                for mode in (
                    ("chosen", "reset", "far") if home == "retain49" else ("chosen",)
                ):
                    rows = [
                        (
                            name,
                            evaluate(row["main"], home, mode),
                            evaluate(row[arm], home, mode),
                        )
                        for name, row in selected
                    ]
                    results[mode] = overlap(rows)
                    data[mode] = rows
                if "far" in data:
                    for i, label in enumerate(("available", "effective")):
                        counts = Counter()
                        for (_, a, b), (_, c, d) in zip(data["reset"], data["far"]):
                            counts[(a[i] and b[i], c[i] and d[i])] += 1
                        results["paired_" + label] = dict(
                            kept=counts[True, True],
                            created=counts[False, True],
                            lost=counts[True, False],
                            neither=counts[False, False],
                        )
    assert result["retain49-0-cut"]["chosen"]["effective"] == [8, 32, 17, 615]
    assert result["reopen49-0-cut"]["chosen"]["effective"] == [0, 11, 10, 427]
    return result


if __name__ == "__main__":
    r = run()
    path = ROOT / "overlap49.json"
    if path.exists():
        assert read(path) == r
    else:
        path.write_bytes((json.dumps(r, indent=1) + "\n").encode())
    for k, s in r.items():
        print(
            k,
            s["chosen"]["available"],
            s["chosen"]["effective"],
            s.get("paired_effective"),
        )
