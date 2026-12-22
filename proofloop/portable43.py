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


def validate_numeric(folder, captured, errors):
    # Exact full digests seen in job 157289534331. No floating-point tolerance changes to scoring.
    win = p.read(p.HERE / "meter.json")["parts"]
    linux = {
        (0, 0): "62a85e5798ec1812bdca12a34eae2ebcde46cf7781c9bafb4834a0013cf9c2c0",
        (1, 0): "679ac85f0bec6a9d2bad6591c16e874143aa388679365b15e16118c388e27a91",
        (0, 1): "1c8cbae64ba0824f8858d3e221dbc83640d6c7c047638c1f105327b5287149c3",
        (1, 1): "5bbead82ccb68a7def455f5a59d3b45b112f8dea628a6fd6a4ec37b9ba2eae8b",
    }
    known = [
        linux[b, v] if t == "bbob" else r["sha"] for r in win for t, b, v in [r["job"]]
    ]
    actual = [r["sha"] for r in captured["parts"]]
    if actual == [r["sha"] for r in win]:
        assert not errors
    else:
        assert actual == known, "unknown exact numerical platform"
        assert errors == [(["bbob", 1, v], "losses") for v in (0, 1)]
    ref = p.read(Path(__file__).with_name("continuous43.json"))
    residuals = []
    total = 0
    for v in (0, 1):
        for b in (0, 1):
            with gzip.open(folder / f"{v}_bbob_{b}.gz", "rt", encoding="utf8") as fp:
                rows = json.load(fp)
            series = ref[f"{v}_{b}"]
            reference = next(
                i
                for i in p.read(Path(__file__).with_suffix(".json"))
                if i["job"] == ["bbob", b, v]
            )
            assert p.digest(series) == reference["losses"]
            for r, history in zip(rows, series, strict=True):
                for i, ((y, _), u) in enumerate(zip(r["raw"], history, strict=True)):
                    total += 1
                    if y != u:
                        residuals.append(
                            (
                                abs(y - u) / max(1.0, abs(y), abs(u)),
                                abs(y - u),
                                r["idx"],
                                i,
                                u,
                                y,
                            )
                        )
    print(
        "NUMERICAL43",
        total,
        len(residuals),
        max(residuals, default=None),
        max(residuals, key=lambda z: z[1], default=None),
        flush=True,
    )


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
    validate_numeric(folder, captured, errors)


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    if len(sys.argv) == 3 and sys.argv[2] == "baseline":
        p.put(
            Path(__file__).with_suffix(".json"),
            compare(folder, p.read(p.HERE / "meter.json")),
        )
    else:
        check(folder)
