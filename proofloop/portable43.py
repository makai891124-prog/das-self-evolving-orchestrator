"""Compare replays at the raw, coordinate, outcome, encoded and fitted layers separately.

This additional audit never edits the original receipts or imports prospective panels into development.
"""

import sys
import numpy as np
from .observe43 import panel as p, train, evolve, language
from pathlib import Path
from unittest.mock import patch
import gzip, json


def compare(folder, meter):
    win = p.read(p.HERE / "meter.json")
    assert [meter[k] for k in ("n", "calls")] == [win[k] for k in ("n", "calls")]
    out = []
    for actual, reference in zip(meter["parts"], win["parts"], strict=True):
        t, b, v = actual["job"]
        with gzip.open(folder / f"{v}_{t}_{b}.gz", "rt", encoding="utf8") as fp:
            rows = json.load(fp)
        assert p.digest(rows) == actual["sha"] and len(rows) == actual["rows"]
        assert all(actual[k] == reference[k] for k in ("job", "rows", "fork_calls"))
        if actual != reference:
            print("DIFFERENT RAW", actual, flush=True)
        raw = [r.pop("raw") for r in rows]
        for h in raw:
            for row in h:
                row[1] = [int(round(x * 10000000)) for x in row[1]]
        out.append(
            dict(
                job=actual["job"],
                outcomes=p.digest(rows),
                positions=p.digest([[x for y, x in a] for a in raw]),
                losses=p.digest([[y for y, x in a] for a in raw]),
            )
        )
    return out


def check(folder):
    # Build a separate manifest. Validate every shard against its own exact digest plus the cross-platform checks.
    captured = {}
    orig = p.read

    def capture(path, data):
        assert path == p.HERE / "meter.json"
        captured.update(data)

    with patch.object(p, "put", capture):
        p.build(folder)
    expected = orig(Path(__file__).with_suffix(".json"))
    actual = compare(folder, captured)
    errors = [
        (a["job"], key)
        for a, b in zip(actual, expected, strict=True)
        for key in a
        if a[key] != b[key]
    ]
    print("cross-platform discrepancies at declared precision", errors, flush=True)

    def both(path):
        return captured if path == p.HERE / "meter.json" else orig(path)

    with patch.object(p, "read", both):
        language.suggest(folder, False)
        evolve.design(folder)
        train.update(folder)
    print(
        "Encoded matrix and all five weight sets verified against the original freeze.",
        flush=True,
    )
    assert not errors


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    if len(sys.argv) == 3 and sys.argv[2] == "baseline":
        p.put(
            Path(__file__).with_suffix(".json"),
            compare(folder, p.read(p.HERE / "meter.json")),
        )
    else:
        check(folder)
