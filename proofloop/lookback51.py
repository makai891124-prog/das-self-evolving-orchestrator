"""Retrospective tests of v50 decisions. Only standard library and old receipts.

python -B -m proofloop.lookback51 PATH_TO_REPLAYED_HISTORY [--check]
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ARMS = ("main", "cut", "bare")
ORDERS = tuple(permutations(range(4)))


def digest(data):
    payload = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    return sha256(payload).hexdigest()


def ranks(values):
    mapping = {v: k for k, v in enumerate(sorted(set(values)))}
    return [mapping[v] for v in values]


def verify(w, z):
    """Align ordinal outcomes and physical aliases on the shared menu."""
    m = (0, 5, 3, 2, 6, 4)
    y, a = z["y"], z["alias"]
    assert len(y) == 21 and len(a) == 24 and len(z["stage"]) == 3
    assert w["start"] == z["start"] and w["x"][:18] == z["root"][:18]
    assert w["improved"] == (z["stage"][0] < z["initial"])
    assert ranks([w["y"][i] for i in m] + w["y"][8:16]) == ranks(
        y[:5] + [y[6]] + z["old"]
    )
    paired = [a[3 + k] for k in (0, 1, 2, 3, 4, 6)]
    for i, r in enumerate(m):
        for j, s in enumerate(m):
            assert (w["a"][r] == w["a"][s]) == (paired[i] == paired[j])
    # The order of two identical purchases cannot change the running minimum.
    outcomes = {}
    for j, value in enumerate(y):
        first, last = a[j // 7], a[3 + j]
        assert first != last and value <= z["stage"][j // 7] <= z["initial"]
        assert outcomes.setdefault(tuple(sorted((first, last))), value) == value
    assert len(set(a)) <= z["calls"] <= len(set(a)) + 8
    if "v50" in w["pick"]:
        assert w["pick"]["router"] == 5 * int(w["x"][4] <= 0)


def load(folder):
    manifest = json.loads((ROOT / "timing51" / "index.json").read_bytes())
    assert len({row["name"] for row in manifest}) == len(manifest) == 60
    rows, calls = {}, 0
    for h, name in enumerate(("construct50", "option50")):
        home = ROOT / name
        stamps = json.loads((home / "remote.json").read_bytes())
        expected = {(t, k): code for part in stamps.values() for t, k, code in part}
        checked = {}
        for log in sorted(manifest, key=lambda item: item["name"]):
            stem = log["name"]
            if not stem.startswith(str(h) + "_"):
                continue
            t, b = stem[2:-1], int(stem[-1])
            with gzip.open(folder / (stem + ".gz")) as stream:
                table = json.load(stream)
            assert digest(table) == log["digest"]
            old = json.loads((home / (stem[2:] + ".json")).read_bytes())
            assert table.keys() == old.keys()
            n = used = 0
            for key, group in sorted(table.items()):
                checked[t, key] = digest(old[key])
                batch, start, mirror = map(int, key.split("_"))
                assert batch == b and start in (0, 1) and mirror in (0, 1)
                assert len(group) == len(old[key]) == 16 - 4 * h
                for idx, rec in enumerate(group):
                    i, j = divmod(idx, 4)
                    for k, arm in enumerate(ARMS):
                        w, z = old[key][idx][arm], rec[arm]
                        assert w["id"] == [b, t, key, i, j, k]
                        assert z["id"] == [2 * h + b, t, key, i, j, k]
                        verify(w, z)
                        rows[h, t, b, i, j, start, mirror, arm] = (w, z)
                        n += 1
                        used += z["calls"]
            assert (n, used) == (log["rows"], log["calls"])
            calls += used
        assert checked == expected and len(checked) == 116
    assert len(rows) == 9744
    return rows, calls


def exact(blocks, preserve):
    """Independent permutations across priors. Synchronize paired starts."""
    dist = Counter({0: 1})
    variable = restricted = score = shifted = actual = 0
    for group in blocks.values():
        assert len(group) == 8
        score += sum(gate * gain for gate, gain, *_ in group.values())
        shifted += sum(gate for gate, *_ in group.values())
        actual += sum(gate * moved for gate, _, moved, _ in group.values())
        local = Counter()
        for perm in ORDERS:
            delta = {
                (s, j): group[s, perm[j]][0] - group[s, j][0] for s, j in group
            }
            # Hold the two margins separately within each start, when requested.
            if any(
                sum(delta[s, j] * group[s, j][k] for j in range(4))
                for s in (0, 1)
                for k in preserve
            ):
                continue
            value = sum(group[s, perm[j]][0] * group[s, j][1] for s, j in group)
            local[value] += 1
        assert local
        variable += len(local) > 1
        restricted += sum(local.values()) < 24
        accum = Counter()
        for x, nx in dist.items():
            for y, ny in local.items():
                accum[x + y] += nx * ny
        dist = accum
    total = sum(dist.values())
    assert score in dist
    mean = Fraction(sum(x * n for x, n in dist.items()), total)
    tail = Fraction(sum(n for x, n in dist.items() if x >= score), total)
    return dict(
        groups=len(blocks),
        restricted=restricted,
        variable=variable,
        triggered=shifted,
        moved=actual,
        net=score,
        mean=str(mean),
        excess=str(score - mean),
        tail_ppm=round(1000000 * tail),
        support=[min(dist), max(dist)],
    )


def timing(rows, arm):
    blocks = defaultdict(dict)
    for (h, t, b, i, j, start, mirror, a), (w, z) in rows.items():
        if h != 1 or a != arm or mirror:
            continue
        y = z["y"]
        gate = int(w["pick"]["router"] == 5)
        gain = int(y[1] < y[0]) - int(y[1] > y[0])
        moved = int(z["alias"][3] != z["alias"][4])
        assert moved or not gain
        blocks[t, b, i][start, j] = (gate, gain, moved, int(w["improved"]))
    assert len(blocks) == 90
    return {
        "counts": exact(blocks, ()),
        "physical": exact(blocks, (2,)),
        "physical_and_improved": exact(blocks, (2, 3)),
    }


def joint(w):
    y = w["y"]
    return y[3] < min(y[8:16] + [y[2], y[5], y[6]])


def envelope(z):
    y = z["y"]
    best = [min(y[i : i + 7]) for i in range(0, 21, 7)]
    return dict(
        stages=z["stage"],
        best=best,
        optimal=[i for i, value in enumerate(y) if value == min(y)],
        first_required=best[0] < min(best[1:]),
        first_excluded=best[0] > min(best[1:]),
    )


def witnesses(rows):
    found = []
    for key, (w, z) in sorted(rows.items()):
        h, t, b, i, j, start, mirror, arm = key
        if mirror or arm != "main" or not joint(w):
            continue
        info = envelope(z)
        y = w["y"]
        assert y[w["pick"]["router"]] > y[3]
        counterparts = {}
        for label, s, flip, a in (
            ("other_start", 1 - start, 0, "main"),
            ("mirror", start, 1, "main"),
            ("cut", start, 0, "cut"),
            ("bare", start, 0, "bare"),
        ):
            p, q = rows[h, t, b, i, j, s, flip, a]
            counterparts[label] = dict(joint=joint(p), **envelope(q))
        found.append(
            dict(
                target=[h, t, b, i, j],
                start=start,
                original=w["id"],
                deployed=w["pick"]["router"],
                joint_beats_local_retry=[y[3] < value for value in y[18:20]],
                joint_rank=y[3],
                local_retry_ranks=y[18:20],
                probes=z["alias"][:3],
                joint_endpoint_uses=z["alias"].count(z["alias"][5]),
                original_probe=z["y"][:7],
                alternatives=z["y"][7:],
                **info,
                paired=counterparts,
            )
        )
    return found


def challenge(rows, h, arm, mirror):
    # Post-hoc falsifier, with the first probe held fixed. Both predicates
    # are observable after 53 purchases, before the terminal score.
    effects = Counter()
    sample = {}
    caught = 0
    for (panel, *_, flip, a), (w, z) in rows.items():
        if (h, arm, mirror) != (panel, a, flip):
            continue
        if not w["improved"] or z["alias"][4] == z["alias"][5]:
            continue
        y = w["y"]
        original = y[w["pick"]["router"]]
        effect = "win" if y[3] < original else "loss" if y[3] > original else "tie"
        effects[effect] += 1
        sample.setdefault(effect, w["id"])
        caught += joint(w) and original > y[3]
    return dict(
        cases=sum(effects.values()),
        win=effects["win"],
        tie=effects["tie"],
        loss=effects["loss"],
        caught=caught,
        examples=sample,
    )


def run(path):
    rows, calls = load(path)
    cases = witnesses(rows)
    transfers = {
        name: {
            encoding: {arm: challenge(rows, h, arm, flip) for arm in ARMS}
            for flip, encoding in enumerate(("native", "mirror"))
        }
        for h, name in enumerate(("construct50", "option50"))
    }
    return dict(
        verified_rows=len(rows),
        audit_calls=calls,
        distinct_targets=len({tuple(z["target"]) for z in cases}),
        cases=cases,
        timing={arm: timing(rows, arm) for arm in ARMS},
        challenge=transfers,
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("grid", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Assertions must be enabled.")
    result = run(args.grid)
    path = ROOT / "lookback51.json"
    if args.check:
        assert json.loads(path.read_bytes()) == result
    else:
        path.write_bytes((json.dumps(result, sort_keys=True, indent=1) + "\n").encode())
    print(result["verified_rows"], len(result["cases"]), result["timing"]["main"])
