"""Validate every archived jump in pure Python. Optionally rerun the compiled search."""

from itertools import combinations, permutations
from pathlib import Path
import json, subprocess, sys
from incidence.corners import BORDERS, joint, relative
from .trade import seed

HERE = Path(__file__).resolve().parent
ID = range(10)
ARMS = {
    "G8": ("source", [8] * 3),
    "G10": ("source", [10] * 3),
    "G12": ("source", [12] * 3),
    "middle13": ("source", [10, 13, 10]),
    "G140": ("source", [14, 11, 12]),
    "G141": ("source", [12, 14, 11]),
    "G142": ("source", [11, 12, 14]),
    "p278jump10": ("p278", [10] * 3),
    "floorchange": ("G12floor", [10] * 3),
    "brokenchange": ("G12broken", [10] * 3),
}
TAGS = ("total", "broken", "floor")
TESTS = ("p278", "G12total", "G12broken", "G12floor")


def points(g):
    return [len(set(zip(x, y))) for x, y in combinations(g, 2)]


def valid(grids):
    assert len(grids) == 3
    for q in grids:
        assert len(q) == 100
        for i in ID:
            assert (
                sorted(q[i::10])
                == sorted(q[i * 10 : i * 10 + 10])
                == list("0123456789")
            )


def audit(record, src, radii, tag):
    raw = record["raw"]
    valid(raw)
    dist = [sum(a != b for a, b in zip(x, y)) for x, y in zip(raw, src)]
    assert dist == record["distance"] and all(x <= y for x, y in zip(dist, radii))
    R, C = record["rows"], record["cols"]
    assert sorted(R) == sorted(C) == list(ID)
    assert record["origin"] == 10 * R[0] + C[0]
    out = []
    for x in raw:
        p = "".join(x[i * 10 + j] for i in R for j in C)
        out.append("".join(str(p[:10].index(v)) for v in p))
    valid(out)
    assert out == record["grids"]
    assert points(out) == points(raw) == record["coverage"]
    for i, g in enumerate(out):
        assert g[:10] == "0123456789" and tuple(map(int, g[::10])) == BORDERS[i]
    if tag != "total":
        assert min(dist) > 0 and max(points(out)) < 100
    return out


def read(folder, name, src):
    def path(suffix):
        return (folder / (name + suffix + ".txt")).read_text().split()

    n, groups, total, inspected, *summaries = path("")
    assert int(n) == 100
    rec = dict(classes=int(groups), candidates=int(total), pairs=int(inspected))
    for summary, tag in zip(summaries, TAGS):
        label, score, low, ties = summary.split("/")
        assert label == tag
        raw = path("-" + tag)
        grids = raw[4:7]
        originals = raw[7:10]
        dist = [sum(x != y for x, y in zip(s, t)) for s, t in zip(src, originals)]
        r, c = [[int(v) >> (4 * i) & 15 for i in ID] for v in raw[10:]]
        assert sum(points(grids)) == int(score) and min(points(grids)) == int(low)
        rec[tag] = dict(
            ties=int(ties),
            origin=int(raw[0]),
            rows=r,
            cols=c,
            raw=originals,
            distance=dist,
            grids=grids,
            coverage=points(grids),
        )
    return rec


def run(folder, label, src, radii=None):
    exe = HERE / "Jump49.cs"
    command = """
 $ErrorActionPreference='Stop'
 Add-Type -Path $args[0]
 if ($args[5] -eq 'weak') {
   foreach ($i in 0,1,2) { [OneMore49]::Run([string[]]$args[2..4],$i,10) }
 } else {
   [Jump49]::Run([string[]]$args[2..4],[int[]]$args[5..7],$args[1],100)
 }
 """
    script = folder / "jump49.ps1"
    script.write_text(command, encoding="utf-8")
    args = [
        "pwsh",
        "-NoProfile",
        "-File",
        str(script),
        str(exe),
        str(folder / label),
        *src,
    ]
    output = subprocess.check_output(
        args + ([str(n) for n in radii] if radii else ["weak"]), text=True
    )
    print(label, output.splitlines()[-1], flush=True)
    if not radii:
        lines = output.strip().splitlines()
        assert len(lines) == 3 and all(
            l.startswith("fixed") or l.endswith(" False") for l in lines
        )
        return lines


def main(path, mode):
    folder = HERE.parent / "state/audit/remote49/jump"
    receipt = HERE / "jump49.json"
    records = json.loads(receipt.read_bytes()) if mode != "collect" else {}
    if mode != "check":
        folder.mkdir(parents=True, exist_ok=True)
    # Reordering the three output roles does not create new border types.
    for u, v, w in permutations(BORDERS):
        assert len(list(joint(relative(u, v), relative(u, w), *BORDERS[1:]))) == 4
    coords = dict(
        source=["".join(map(str, g)) for g in seed(Path(path))],
        p278=json.loads((HERE / "border48.json").read_bytes())["witnesses"]["278"],
    )
    for key, (origin, radii) in ARMS.items():
        src = coords[origin]
        if mode == "collect":
            records[key] = read(folder, key, src)
        if mode == "all" or mode == "small" and key in ("G8", "G10"):
            run(folder, key, src, radii)
            assert records[key] == read(folder, key, src)
        for tag in TAGS:
            coords[key + tag] = audit(records[key][tag], src, radii, tag)
        print(key, records[key]["candidates"], *[points(coords[key + t]) for t in TAGS])
    if mode in ("collect", "small", "all"):
        single = {k: run(folder, k, coords[k]) for k in TESTS}
        if mode == "collect":
            assert not receipt.exists()
            records["single"] = single
            receipt.write_text(json.dumps(records, indent=1) + "\n", encoding="utf-8")
        else:
            assert records["single"] == single


if __name__ == "__main__":
    mode = sys.argv[2] if len(sys.argv) > 2 else "check"
    assert mode in ("collect", "check", "small", "all")
    main(sys.argv[1], mode)
