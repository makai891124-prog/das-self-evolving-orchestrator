"""Tool withdrawal. A fresh worker has no third-party packages and no external action scores."""

import sys, json
from pathlib import Path

if not (sys.flags.isolated and sys.flags.no_site):
    raise SystemExit("requires -I -S")
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from proofloop.value.worker import check
from proofloop.boundary.signals import compile_signals, observe, field, field_choice


def main():
    spec = json.loads(sys.stdin.readline())
    if any(k in sys.modules for k in ["site", "numpy", "sklearn", "scipy", "torch"]):
        raise RuntimeError("unexpected package")
    functions = compile_signals(spec)
    sys.addaudithook(check)
    for line in sys.stdin:
        mode, x, y, q = json.loads(line)
        if mode == "observe":
            value = observe(functions, x, y)
        else:
            pieces = field(x, y, q, functions)
            value = [field_choice(pieces, p) for p in mode]
        print(json.dumps(value), flush=True)


if __name__ == "__main__":
    main()
