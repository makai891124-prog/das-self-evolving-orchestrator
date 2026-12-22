"""Replay all 777 fixed pairs against unrestricted replacement of the last square."""

from .jump49 import valid, BORDERS, points, HERE
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, sys, json

COMMAND = """
param([string]$engine, [string]$tasks)
$ErrorActionPreference='Stop'
Add-Type -Path $engine
foreach($task in Get-Content -LiteralPath $tasks) {
    $p=$task.Split(' ')
    [OneMore49]::Run([string[]]$p[1..3],[int]$p[0],10)
}
"""


def check():
    records = json.loads((HERE / "pairs49.json").read_bytes())
    source = json.loads((HERE / "jump49.json").read_bytes())["G12"]
    seeds = {
        "G12" + name: source[name]["grids"] for name in ("floor", "total", "broken")
    }
    seeds["all278"] = json.loads((HERE / "border48.json").read_bytes())["witnesses"][
        "278"
    ]
    assert len(records) == len({tuple(a[:3]) for a in records}) == 777
    for k, x, y, stage, name, h, j, d in records:
        assert stage in ("plan", "second", "radius")
        h, j = int(h), int(j)
        assert sorted((h, j, k)) == [0, 1, 2]
        grids = [x, y]
        grids.insert(k, seeds[name][k])
        valid(grids)
        for i, g in enumerate(grids):
            assert g[:10] == "0123456789" and tuple(map(int, g[::10])) == BORDERS[i]
        assert grids[h] == seeds[name][h]
        assert sum(u != v for u, v in zip(grids[j], seeds[name][j])) == int(d)
        assert len(set(zip(x, y))) >= 90
        yield k, grids, len(set(zip(x, y)))


def solve(cases):
    with TemporaryDirectory() as folder:
        ps = Path(folder) / "solve.ps1"
        data = Path(folder) / "pairs.txt"
        ps.write_text(COMMAND, encoding="utf8")
        data.write_text(
            "".join(f"{k} {' '.join(grids)}\n" for k, grids, _ in cases),
            encoding="utf8",
        )
        lines = subprocess.check_output(
            [
                "pwsh",
                "-NoProfile",
                "-File",
                str(ps),
                str(HERE / "Jump49.cs"),
                str(data),
            ],
            text=True,
        ).splitlines()
        assert len(lines) == len(cases)
        nodes = 0
        for (k, grids, n), line in zip(cases, lines):
            a, b, c, d, e = line.split()
            assert (a, int(b), int(c), e) == ("checked", k, n, "False")
            nodes += int(d)
        return nodes


if __name__ == "__main__":
    cases = list(check())
    print("fixed pairs", len(cases), flush=True)
    if sys.argv[1:] == ["solve"]:
        with ThreadPoolExecutor(3) as pool:
            print("nodes", sum(pool.map(solve, [cases[i::3] for i in range(3)])))
