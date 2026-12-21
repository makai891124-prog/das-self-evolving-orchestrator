"""Secondary diagnostics. Permute the evidence without changing the total number of B decisions."""

import json
from pathlib import Path
from collections import Counter
from hashlib import sha256

ROOT = Path(__file__).parent


def rotate(block, name):
    choices = [g["move"] for g in block]
    scores = [sum(r[name] for r in g["outcomes"]) for g in block]
    n = len(choices)
    shifts = [sum(scores[i] * choices[(i + s) % n] for i in range(n)) for s in range(n)]
    # Include identity in the mean across rotations, i.e. each donor appears once per recipient.
    assert sum(shifts) == sum(scores) * sum(choices)
    return dict(
        aligned=shifts[0],
        rotations=shifts,
        above=sum(u > shifts[0] for u in shifts[1:]),
        equal=sum(u == shifts[0] for u in shifts[1:]),
    )


def detail(block):
    moment = rotate(block, "pair")
    after = rotate(block, "future")
    counts = Counter()
    samples = {}
    for g in block:
        e = g["e"]
        alt = g["controls"]
        for j, row in enumerate(g["outcomes"]):
            now, later = row["pair"], row["future"]
            if now * later < 0:
                counts["reversed"] += 1
                samples.setdefault("reversed", [g["i"], g["u"], j, now, later])
            if g["alarm"] and alt["filtered"] != g["move"]:
                counts["alarm_changes"] += 1
                counts["alarm_gain"] += row["control"]["filtered"]
            if alt["veto"] != g["move"]:
                counts["appeal_changes"] += 1
                counts["appeal_gain"] -= row["control"]["veto"]
            if alt["filtered"] != g["move"]:
                counts["changed_by_filter"] += 1
            if now and g["move"] != int(now > 0):
                counts["missed_oracle"] += 1
        if g["claims"]["amount"] != g["claims"]["net"]:
            samples.setdefault("scale", [g["i"], g["u"], e, g["seen"]])
    return dict(now=moment, after=after, events=counts, witness=samples)


def evidence38():
    blocks = {}
    jobs = json.loads((ROOT / "refute" / "remote.json").read_bytes())
    verified = {
        (tag, key): digest for entries in jobs.values() for tag, key, digest in entries
    }
    assert len(verified) == 28
    for tag in ["bits", "bbob", "cuts", "digits"]:
        data = json.loads((ROOT / "refute" / (tag + ".json")).read_bytes())
        for key, groups in data.items():
            digest = sha256(
                json.dumps(groups, sort_keys=True, separators=(",", ":")).encode(
                    "ascii"
                )
            ).hexdigest()
            assert verified.pop((tag, key)) == digest, (tag, key)
            blocks[tag + "_" + key] = detail(groups)
    assert not verified
    totals = {}
    for flip in (0, 1):
        sub = [v for k, v in blocks.items() if k.endswith(str(flip))]
        c = Counter()
        for r in sub:
            c.update(r["events"])
        for name in ["now", "after"]:
            q = [r[name] for r in sub]
            c[name + "_net"] = sum(r["aligned"] for r in q)
            c[name + "_expected"] = round(
                sum(sum(r["rotations"]) / len(r["rotations"]) for r in q), 6
            )
            c[name + "_beats_all"] = sum(r["above"] + r["equal"] == 0 for r in q)
        totals[str(flip)] = dict(c)
    return dict(totals=totals, clusters=blocks)


if __name__ == "__main__":
    d = evidence38()
    p = ROOT / "evidence38.json"
    if not p.exists():
        p.write_text(json.dumps(d, indent=1) + "\n", encoding="utf8")
    assert json.loads(p.read_bytes()) == d
    print(d["totals"])
