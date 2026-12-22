"""Revisit two v49 receipt sets. No model imports, fitting, or new evaluations.

IDs of purchased points and ranks are local to a single receipt. Between
configurations we join target keys only. Run python -B -m proofloop.revisit50.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).parent
ARMS = ("main", "cut", "bare")
PERMS = tuple(permutations(range(4)))


def digest(a):
    return sha256(
        json.dumps(a, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def tally(values):
    c = Counter(values)
    return [c[1], c[-1], c[0]]


def compare(a, b):
    return int(a < b) - int(a > b)


def flags(z, retention):
    # Endpoints are minima over the whole paid path. Duplicate action
    # indices can be aliases, including "reserved" slots that call full read.
    y, m, h = z["scores"], z["moves"], z["order"]
    assert len(y) == len(m) == 128 and len(h) == len(z["obs"]) == 16
    seen = {}
    suffix = {}
    for j, (u, v) in enumerate(h):
        assert u != v and h[j // 4 * 4][0] == u
        offset = j * 8
        signature = (m[offset : offset + 8], y[offset : offset + 8], z["obs"][j])
        assert suffix.setdefault((u, v), signature) == signature
        for k in range(8):
            index = offset + k
            w = m[index]
            assert w not in (u, v)
            assert seen.setdefault((u, v, w), y[index]) == y[index]
            if k >= 4:
                alt = h[4 * (j // 4) + k - 4][1]
                assert w == (m[offset] if v == alt else alt)
    raw = [v for u, v in h[:4]]
    order = []
    for j in (0, 1, 3, 2):
        if raw[j] not in [raw[t] for t in order]:
            order.append(j)
    ready = len(order) >= 3
    if retention:
        if ready:
            _, a, b = order[:3]
            bit = z["obs"][0][2] < z["obs"][0][3]
            left, right = 4 + a, 4 + b
            assert z["actual"][:4] == [
                right if bit else left,
                left,
                right,
                left if bit else right,
            ]
            assert y[z["actual"][4]] == y[8 * a + 4 + b]
        else:
            assert z["actual"][:5] == [0] * 5
    else:
        assert z["actual"][0] == int(z["x"][11] <= 0)
    # Changing the order of two different reservations cannot change the outcome.
    genuine = [4 + j for j, t in enumerate(raw) if t != raw[0]]
    alternatives = []
    for a, b in combinations(range(4), 2):
        if raw[a] != raw[b]:
            assert y[8 * a + 4 + b] == y[8 * b + 4 + a]
            alternatives.append(y[8 * a + 4 + b])
    if genuine:
        assert min(y[j] for j in genuine) == min(alternatives)
    blocked = ready and y[0] < min(y[j] for j in genuine)
    prior = compare(min(y[j] for j in genuine), y[0]) if ready else None
    assert blocked == (prior == -1)
    # Compare the same physical first 53 purchases across all terminal slots.
    changes = [k for k in range(1, 8) if y[k] != y[0]]
    gains = [k for k in changes if y[k] < y[0]]
    assert not changes or all(m[k] != m[0] for k in changes)
    return dict(
        ready=ready,
        blocked=blocked,
        prior=prior,
        old_has_read=m[0] in raw,
        pair=ready and y[4 + order[1]] != y[4 + order[2]],
        available=m[0] != m[1],
        decisive=y[0] != y[1],
        direction=compare(y[1], y[0]),
        expanded=bool(changes),
        gain=bool(gains),
        offer_mask=tuple(v != m[0] for v in m[:8]),
        relative=tuple(compare(y[j], y[0]) for j in range(8)),
        gains=gains,
        changes=changes,
        prefix=z["prefix"],
        probe=z["obs"][0],
        shape=[len(set(raw)), len(set(m[:4])), len(set(m[:8]))],
    )


def trace_block(z):
    y, m, h = z["scores"], z["moves"], z["order"]
    excluded = m[0]
    assert excluded not in [x for p in h[:4] for x in p]
    alternative = {}
    for prefix, n in ((53, 8), (52, 32), (51, 128)):
        # Forbid the physical point everywhere, even if it occurs earlier
        # than the last move. Collapse aliases of an ordered physical path.
        paths = {}
        for i in range(n):
            path = (*h[i // 8], m[i])
            if excluded not in path:
                paths.setdefault(path, i)
        assert paths
        choice = min(paths.values(), key=lambda i: (y[i], i))
        alternative[str(prefix)] = dict(
            paths=len(paths),
            best_slot=choice,
            versus_read=compare(y[choice], y[0]),
            nonlosing_paths=sum(y[i] <= y[0] for i in paths.values()),
        )
    series = [alternative[str(j)]["versus_read"] for j in (53, 52, 51)]
    assert series == sorted(series)
    return dict(
        id=z["id"],
        terminal=excluded,
        fallback_slots=[i for i in range(4, 8) if m[i] == excluded],
        read_without_ban=[compare(min(y[:k]), y[0]) for k in (8, 32, 128)],
        without_point=alternative,
    )


def load(home):
    folder = ROOT / home
    retention = home == "retain49"
    count, epoch = (3, 10) if retention else (2, 12)
    manifest = json.loads((folder / "remote.json").read_bytes())
    records = [tuple(v) for shard in manifest.values() for v in shard]
    refs = {(t, k): h for t, k, h in records}
    assert len(records) == len(refs) == 108
    tags = sorted({t for t, k in refs})
    assert len(tags) == 14
    rows = {}
    audit = []
    for t in tags:
        for b in (0, 1):
            doc = json.loads((folder / f"{t}{b}.json").read_bytes())
            assert set(doc) == {
                f"{b}_{s}_{m}" for s in (0, 1) for m in range(1 + (t != "bbob"))
            }
            for key, group in sorted(doc.items()):
                assert len(group) == 4 * count and digest(group) == refs.pop((t, key))
                for number, record in enumerate(group):
                    i, j = divmod(number, 4)
                    for a, arm in enumerate(ARMS):
                        z = record[arm]
                        assert z["id"] == [epoch + b, t, key, i, j, a]
                        idx = (t, b, i, j, int(key[2]), int(key[4]), arm)
                        assert idx not in rows
                        rows[idx] = r = flags(z, retention)
                        if (
                            retention
                            and r["blocked"]
                            and key[-1] == "0"
                            and arm == "main"
                        ):
                            audit.append(trace_block(z))
    assert not refs and len(rows) == 108 * count * 4 * 3
    return rows, audit, digest(sorted(records))


def match(data, other, swap=0, flip=0, mirror=0):
    pairs = []
    for k, r in data.items():
        t, b, i, j, s, m, a = k
        if m != mirror or a != "main":
            continue
        alt = (t, b, i, j, s ^ swap, m ^ flip, other)
        if alt not in data:
            assert t == "bbob" and flip
            continue
        pairs.append((k, r, data[alt]))
    return pairs


def counts(pairs, event):
    a = Counter((r[event], q[event]) for _, r, q in pairs)
    return [a[True, True], a[True, False], a[False, True], a[False, False]]


def transition(r, q, focal):
    if focal == "blocked":
        if not q["ready"]:
            return "no_menu"
        if q["blocked"]:
            return "still_blocked"
        if q["prior"] > 0:
            return "now_wins"
        return "tie_includes_read" if q["old_has_read"] else "other_tie"
    if not q["available"]:
        return "same_point"
    if not q["decisive"]:
        return "different_points_tied"
    return (
        "same_direction" if r["direction"] == q["direction"] else "opposite_direction"
    )


def paired_view(pairs, focal):
    joint = [(k, r, q) for k, r, q in pairs if r[focal] and q[focal]]
    return dict(
        n=len(pairs),
        left_event_transitions=Counter(
            transition(r, q, focal) for k, r, q in pairs if r[focal]
        ),
        right_event_transitions=Counter(
            transition(q, r, focal) for k, r, q in pairs if q[focal]
        ),
        counts={
            u: counts(pairs, u)
            for u in (
                "ready",
                "blocked",
                "pair",
                "available",
                "decisive",
                "expanded",
                "gain",
            )
        },
        common_targets=len({k[:4] for k, r, q in joint}),
        same_probe_summary=sum(r["probe"] == q["probe"] for k, r, q in joint),
        focal_joint=[list(k[:6]) for k, r, q in joint],
        directions=(
            [[r["direction"], q["direction"]] for k, r, q in joint]
            if focal == "decisive"
            else []
        ),
        expanded_common_slot=sum(
            bool(set(r["changes"]) & set(q["changes"])) for k, r, q in pairs
        ),
        gains_common_slot=sum(
            bool(set(r["gains"]) & set(q["gains"])) for k, r, q in pairs
        ),
        gain_by_slot=[
            sum(j in r["gains"] and j in q["gains"] for k, r, q in pairs)
            for j in range(8)
        ],
        same_nonzero_direction=sum(
            r["direction"] * q["direction"] > 0 for k, r, q in pairs
        ),
        opposite_direction=sum(
            r["direction"] * q["direction"] < 0 for k, r, q in pairs
        ),
    )


def convolve(hist, dist):
    new = Counter()
    for u, n in hist.items():
        for v, m in dist.items():
            new[u + v] += n * m
    return new


def permutation(pairs, event, condition=None):
    # Within a domain, batch and prior, permute the four j labels in the
    # right front as whole targets, jointly across both starting designs.
    groups = defaultdict(dict)

    def coincides(left, right):
        if event == "common_gain":
            return bool(set(left["gains"]).intersection(right["gains"]))
        return left[event] and right[event]

    for (tag, b, i, j, s, m, arm), a, c in pairs:
        groups[tag, b, i][j, s] = a, c
    dist = Counter({0: 1})
    observed = mobile = 0
    possible = []
    for key, block in sorted(groups.items()):
        assert len(block) == 8
        hist = Counter()
        for perm in PERMS:
            if condition and any(
                block[j, s][1][condition] != block[perm[j], s][1][condition]
                for j, s in block
            ):
                continue
            joint = sum(
                coincides(block[j, s][0], block[perm[j], s][1]) for j, s in block
            )
            hist[joint] += 1
        obs = sum(coincides(a, c) for a, c in block.values())
        assert obs in hist
        if max(hist):
            possible.append(
                dict(
                    source=list(key),
                    observed=obs,
                    hist={str(k): v for k, v in hist.items()},
                )
            )
        observed += obs
        mobile += len(hist) > 1
        dist = convolve(hist, dist)
    total = sum(dist.values())
    mean = Fraction(sum(j * n for j, n in dist.items()), total)
    below = Fraction(sum(n for j, n in dist.items() if j <= observed), total)
    above = Fraction(sum(n for j, n in dist.items() if j >= observed), total)
    zero = Fraction(dist[0], total)
    return dict(
        groups=len(groups),
        variable_groups=mobile,
        observed=observed,
        expected=str(mean),
        support=[min(dist), max(dist)],
        prob_zero=str(zero),
        prob_zero_decimal=float(zero),
        lower_tail=str(below),
        upper_tail=str(above),
        feasible=possible,
    )


def nested_zero(pairs, event, depth):
    # Sensitivity to exchange of whole priors in the same family. These are
    # weaker conditioning choices: i and batch may encode difficulty.
    cells = defaultdict(lambda: defaultdict(dict))
    for (tag, b, i, j, s, m, arm), a, c in pairs:
        key = (tag, b, i)
        cells[key[:depth]][key][j, s] = a[event], c[event]
    distribution = Counter({0: 1})
    variable = 0
    for groups in cells.values():
        assert len(groups) == 2 ** (3 - depth)
        kernels = {}
        for u, left in groups.items():
            for v, right in groups.items():
                kernels[u, v] = Counter(
                    sum(left[j, s][0] and right[perm[j], s][1] for j, s in left)
                    for perm in PERMS
                )
        hist = Counter()
        for perm in permutations(groups):
            h = Counter({0: 1})
            for u, v in zip(groups, perm):
                h = convolve(h, kernels[u, v])
            hist.update(h)
        variable += len(hist) > 1
        distribution = convolve(distribution, hist)
    n = sum(distribution.values())
    p = Fraction(distribution[0], n)
    return dict(
        groups=len(cells),
        variable_groups=variable,
        prob_zero=str(p),
        prob_zero_decimal=float(p),
        support=[min(distribution), max(distribution)],
        expected=str(Fraction(sum(x * y for x, y in distribution.items()), n)),
    )


def levels(pairs, event):
    result = {}
    for name, indices in dict(
        domain=[0],
        batch=[0, 1],
        prior=[0, 1, 2],
        prior_start=[0, 1, 2, 4],
        target=[0, 1, 2, 3],
    ).items():
        left = {tuple(k[i] for i in indices) for k, r, q in pairs if r[event]}
        right = {tuple(k[i] for i in indices) for k, r, q in pairs if q[event]}
        result[name] = dict(
            left=len(left),
            right=len(right),
            both=len(left & right),
            shared=[list(x) for x in sorted(left & right)],
        )
    return result


def recurrence(data, event):
    # Union across starts/encodings, still counting each target only once.
    result = {}
    for context in ("original", "either"):
        targets = defaultdict(lambda: defaultdict(list))
        for (t, b, i, j, s, m, a), r in data.items():
            if context == "original" and m:
                continue
            hist = targets[t, b, i, j]
            if r[event]:
                hist[a].append([s, m])
        stats = {}
        for other in ("cut", "bare"):
            ids = [k for k, z in targets.items() if z["main"] and z[other]]
            stats[other] = dict(
                right=sum(bool(z[other]) for z in targets.values()),
                joint=len(ids),
                focal_targets=[list(k) for k in sorted(ids)],
                same_configuration=sum(
                    bool([x for x in targets[k]["main"] if x in targets[k][other]])
                    for k in ids
                ),
            )
        result[context] = dict(
            n=len(targets), main=sum(bool(z["main"]) for z in targets.values()), **stats
        )
    return result


def analyze(home):
    data, audit, hashes = load(home)
    focal = "blocked" if home == "retain49" else "decisive"
    rows = match(data, "cut")
    native = [(k, a) for k, a, c in rows]
    out = dict(
        source_manifest=hashes,
        focal=focal,
        stage_counts={
            a: sum(r[a] for k, r in native)
            for a in ("ready", "blocked", "pair", "available", "decisive", "expanded")
        },
        recurrence=recurrence(data, focal),
        levels=levels(rows, focal),
        alignment={},
        tests={},
    )
    for arm in ARMS:
        for label, swap, flip, mirror in (
            ("same", 0, 0, 0),
            ("other_start", 1, 0, 0),
            ("mirror", 0, 1, 0),
            ("mirror_other_start", 1, 1, 0),
            ("mirrored_both", 0, 0, 1),
        ):
            samples = match(data, arm, swap, flip, mirror)
            # Only one orientation for a same-front exchange of starts.
            if arm == "main":
                if label in ("same", "mirrored_both"):
                    continue
                if label == "other_start":
                    samples = [p for p in samples if p[0][4] == 0]
            out["alignment"][f"{arm}_{label}"] = paired_view(samples, focal)
    for arm in ("cut", "bare"):
        aligned = match(data, arm)
        out["tests"][arm] = permutation(aligned, focal)
    if home == "retain49":
        assert len(audit) == 45 and len(rows) == 672
        out["reservations"] = dict(
            cases=audit,
            distinct_targets=len({k[:4] for k, r in native if r["blocked"]}),
            by_domain=Counter(k[0] for k, r in native if r["blocked"]),
            fallback_counts=Counter(str(len(z["fallback_slots"])) for z in audit),
            strict_losses_by_target={
                str(p): len(
                    {
                        (z["id"][0], z["id"][1], z["id"][3], z["id"][4])
                        for z in audit
                        if z["without_point"][str(p)]["versus_read"] < 0
                    }
                )
                for p in (53, 52, 51)
            },
            without_point={
                str(p): tally(z["without_point"][str(p)]["versus_read"] for z in audit)
                for p in (53, 52, 51)
            },
            without_ban={
                str(p): tally(z["read_without_ban"][j] for z in audit)
                for j, p in enumerate((53, 52, 51))
            },
        )
    else:
        assert counts(rows, focal) == [0, 11, 10, 427]
        out["tests"]["cut_condition_availability"] = permutation(
            rows, focal, "available"
        )
        out["tests"]["cut_expanded"] = permutation(rows, "expanded")
        out["tests"]["cut_gain"] = permutation(rows, "gain")
        out["tests"]["cut_common_gain"] = permutation(rows, "common_gain")
        for marker in ("offer_mask", "gain"):
            out["tests"]["common_fixed_" + marker] = permutation(
                rows, "common_gain", marker
            )
        out["slot_risks"] = [
            dict(
                slot=j,
                main=tally(a["relative"][j] for k, a, c in rows),
                cut=tally(c["relative"][j] for k, a, c in rows),
                both_win=sum(
                    min(a["relative"][j], c["relative"][j]) > 0 for k, a, c in rows
                ),
                both_lose=sum(
                    max(a["relative"][j], c["relative"][j]) < 0 for k, a, c in rows
                ),
                opposite=sum(
                    a["relative"][j] * c["relative"][j] < 0 for k, a, c in rows
                ),
            )
            for j in range(8)
        ]
        out["common_gain_cases"] = [
            dict(idx=list(k[:6]), slots=sorted(set(a["gains"]) & set(c["gains"])))
            for k, a, c in rows
            if set(a["gains"]) & set(c["gains"])
        ]
        assert (
            len(out["common_gain_cases"]) == out["tests"]["cut_common_gain"]["observed"]
        )
        out["common_gain_sensitivity"] = {}
        for name, section in (
            (
                "without_maxflow_star",
                [p for p in rows if p[0][0] not in ("maxflow", "star")],
            ),
            ("mirror", match(data, "cut", mirror=1)),
            ("cross_start", match(data, "cut", swap=1)),
            ("bare", match(data, "bare")),
        ):
            report = permutation(section, "common_gain")
            report.pop("feasible")
            out["common_gain_sensitivity"][name] = report
        out["tests"]["same_family_batch"] = nested_zero(rows, focal, 2)
        out["tests"]["same_family"] = nested_zero(rows, focal, 1)
        assert (
            nested_zero(rows, focal, 3)["prob_zero"] == out["tests"]["cut"]["prob_zero"]
        )
        out["naive_zero"] = comb(448 - 11, 10) / comb(448, 10)
        out["cases"] = [
            dict(
                idx=list(k[:6]),
                front=arm,
                direction=r["direction"],
                partner_available=q["available"],
                partner_slots=q["changes"],
            )
            for k, a, c in rows
            for arm, r, q in (("main", a, c), ("cut", c, a))
            if r[focal]
        ]
    return out


def run():
    return {tag: analyze(tag) for tag in ("retain49", "reopen49")}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    result = run()
    file = Path(__file__).with_suffix(".json")
    encoded = (json.dumps(result, sort_keys=True, indent=1) + "\n").encode()
    if file.exists():
        assert file.read_bytes().replace(b"\r\n", b"\n") == encoded
    else:
        file.write_bytes(encoded)
    print(
        "REVISIT",
        result["retain49"]["reservations"]["without_point"],
        result["reopen49"]["tests"]["cut"]["prob_zero"],
    )
