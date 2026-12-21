"""Isolated inference worker. One JSON request per paid prefix, no task identifiers."""

import sys
from pathlib import Path
import json

if not (sys.flags.isolated and sys.flags.no_site):
    raise SystemExit("requires -I -S")
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from proofloop.value.core import choose, scale, original, point
from proofloop.summit.program import parse, run


def check(event, args):
    if event.startswith(
        ("socket.", "subprocess.", "ctypes.", "os.system", "os.spawn", "os.exec")
    ):
        raise PermissionError(event)
    if event == "open":
        raise PermissionError("file access disabled after startup")
    if event == "import" and args[0].split(".")[0] not in sys.stdlib_module_names:
        raise PermissionError("no external modules")


def main():
    spec = json.loads(sys.stdin.readline())
    rule = spec["stop"]
    fn = parse(rule["source"], "need") if rule.get("source") else None
    if any(
        m in sys.modules
        for m in ["numpy", "sklearn", "scipy", "torch", "requests", "site"]
    ):
        raise RuntimeError("contamination")
    sys.addaudithook(check)
    for line in sys.stdin:
        arm, features, paid, queries = json.loads(line)
        loss = scale(paid)
        if arm == "masked":
            loss = [0] * len(paid)
        if arm == "reversed":
            loss = loss[::-1]
        if arm == "prefix":
            features, loss = features[:4], scale(paid[:4])
        stop = arm == "priced" and (
            len(paid) >= rule["cap"]
            or (
                fn
                and len(paid) >= rule["start"]
                and run(fn, loss) * rule["direction"] <= rule["cut"]
            )
        )
        print(
            -1
            if stop
            else choose(
                spec["mode"],
                features,
                loss,
                queries,
                original if arm == "before" else point,
            ),
            flush=True,
        )


if __name__ == "__main__":
    main()
