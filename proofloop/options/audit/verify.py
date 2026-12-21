"""Complete all eight matched restart phases, using only the frozen paired outcomes."""

import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TAGS = ("bits", "bbob", "cuts", "routes")


def load(path):
    return json.loads(path.read_bytes())


def audit(data):
    assert len(data) % 8 == 0
    result = []
    for phase in range(8):

        def step(r):
            return 4 * r["c"] + r["t"]

        keys = [step(r) for r in data]
        assert all(
            set(keys[i : i + 8]) == set(range(8)) for i in range(0, len(data), 8)
        )
        assert keys.count(phase) == len(data) // 8
        out = {}
        for rival in data[0]["restart"]:
            z = Counter(
                r["restart" if step(r) == phase else "delta"][rival] for r in data
            )
            out[rival] = [z[1], z[-1], z[0]]
        result.append(out)
    return dict(calls=18 * (len(data) + len(data) // 8), phases=result)


def calculate():
    seen = {tag: load(ROOT.parent / (tag + ".json")) for tag in TAGS}
    panels = {
        k: [row for tag in TAGS for row in seen[tag][k]["records"]]
        for k in seen[TAGS[0]]
    }
    assert len(panels) == 4 and all(len(rows) == 976 for rows in panels.values())
    return dict(
        all=audit(sum(panels.values(), [])),
        parts={k: audit(v) for k, v in panels.items()},
    )


if __name__ == "__main__":
    from hashlib import sha256

    challenge = load(ROOT / "sensitivity.json")
    checks = set()
    for item in challenge["samples"]:
        s = item["stats"]
        win = s[0] > s[1]
        msg = (
            challenge["pattern"]
            .replace("<scores>", str(s))
            .replace("<won>", str(win))
            .replace("<incumbent>", str(["abs" if win else "base", 0]))
        )
        key = [challenge["system"], msg, item["seed"], 38, 0.2]
        answer = item["sample"]
        assert sha256(json.dumps(key).encode()).hexdigest() == answer["sha"]
        assert json.loads(answer["text"].replace("```json", "").replace("```", "")) == [
            "PROBE"
        ]
        checks.add((item["seed"], tuple(s)))
    assert len(checks) == 12
    result = calculate()
    assert result == load(ROOT / "paid.json")
    for k in result["all"]["phases"][0]:
        print(k, [s[k][:2] for s in result["all"]["phases"]])
