"""Freeze a two-step router and score its actual path before opening any fork."""

from .learn import *
from .. import panels51 as panel


def seal():
    assert prev.seal() == read(prev.HOME / "seal.json")
    files = list(HOME.glob("*.py")) + [
        HOME / (z + ".json")
        for z in "assets advice sources programs index models".split()
    ]
    return f.hashes(
        files
        + [
            HOME / "plan.md",
            prev.HOME / "seal.json",
            b.SRC / "panels51.py",
            b.SRC / "panels51.md",
        ]
    )


def score(tape, route, context, live):
    rule = live["models"][live["selected"]]
    end, j, features = execute(
        tape,
        context,
        lambda x: decision(rule["early"], x),
        lambda i, x, l: decision(rule["late"][i], l),
    )
    refs = b.references(tape, route)
    z, values = expand(tape, context, refs)
    assert values[j] == end and z["late"][j // N] == features and j == pick(rule, z)
    z["actual"] = j
    return z, end


def collect(task, home, stamp, pair, stage):
    t, i = pair
    policy = read(home / "models.json")[-1]
    table = record(task, t, i, stage + i, lambda *args: score(*args, policy))
    for k, group in table.items():
        print(stamp, t, k, digest(group), flush=True)
    path = home / f"{t}{i}.json"
    if path.exists():
        assert read(path) == table
    else:
        path.write_bytes(
            (json.dumps(table, sort_keys=True, separators=(",", ":")) + "\n").encode()
        )


def job(pair):
    collect(panel, HOME, "TIMING51", pair, 4)


if __name__ == "__main__":
    f.launch(panel, HOME, seal, job)
