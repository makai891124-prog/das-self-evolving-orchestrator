"""Locked external replication. Expose no new datasets to the program generator."""

from hashlib import sha256
from pathlib import Path
import json, sys
from unittest.mock import patch
from ..boundary import external
from ..observe import tables
from ..boundary_confirmation import seal as previous_seal
from ..boundary.experiment import block
from .audit import report, decide, HERE, read, put, arm
from .propose import PAST

R = {
    "LifeCycleSavings": ("datasets", 50, [2, 3, 4, 5, 1]),
    "swiss": ("datasets", 47, [2, 3, 4, 5, 6, 1]),
    "USArrests": ("datasets", 50, [1, 2, 3, 4]),
    "birthwt": ("MASS", 189, [2, 3, 4, 5, 6, 7, 8, 9, 10]),
    "crabs": ("MASS", 200, [4, 5, 6, 7, 8]),
    "GAGurine": ("MASS", 314, [1, 2]),
}
P = {
    "1029_LEV": 1000,
    "542_pollution": 60,
    "560_bodyfat": 252,
    "690_visualizing_galaxy": 323,
    "557_analcatdata_apnea1": 475,
    "505_tecator": 240,
}


def collection():
    # Entire source held out. Predictions and alternatives stay fixed across folds.
    predictions = read(HERE / "predictions.json")
    stage = read(HERE / "trained.json")["stages"][-1]
    review = read(HERE / "refuted.json")
    specific = {}
    for entry in predictions["claims"]:
        for ctrl in entry["controls"].values():
            specific[tuple(ctrl["gain"])] = 1
    score = {}
    for i in range(3):
        stats = {k: [0, 0, 0] for k in predictions["training"]}
        for g in specific:
            fold = g[6 * i : 6 * i + 6]
            for k, accept in decide(stage, review, g[: 6 * i] + g[6 * i + 6 :]).items():
                stats[k][2 if not accept else 0 if sum(fold) > 0 else 1] += 1
        score[str(i)] = stats
    chosen = max(
        predictions["training"],
        key=lambda k: sum(q[k][0] - q[k][1] for q in score.values()),
    )
    return dict(folds=score, chosen=chosen, unit="collection")


def seal():
    if previous_seal() != read(PAST / "second_lock.json"):
        raise ValueError("upstream drift")
    files = (
        list(HERE.glob("*.py"))
        + [
            HERE / (k + ".json")
            for k in (
                "drafts",
                "repairs",
                "trained",
                "review",
                "refuted",
                "predictions",
                "folds",
            )
        ]
        + [PAST / "confirmation.json"]
    )
    return {
        f.relative_to(HERE.parent)
        .as_posix(): sha256(f.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for f in sorted(files)
    }


def run(folder, tag):
    if seal() != read(HERE / "lock.json") or collection() != read(HERE / "folds.json"):
        raise ValueError("sealed protocol changed")
    names, seed = {"r": (R, 18017001), "p": (P, 18203003)}[tag]
    folder.mkdir(exist_ok=True, parents=True)
    dest = HERE / (tag + ".json")
    digests = read(dest)["pins"] if dest.exists() else {}
    batches = {}
    pins = {}
    spec = read(PAST / "trained.json")
    # Extend the source registry for this run without modifying prior versions on disk.
    with patch.dict(external.SMALL, R), patch.dict(tables.P, P):
        for j, name in enumerate(names):
            fetch = external.acquire if tag == "r" else tables.load
            data, pins[name] = fetch(name, folder, digests.get(name))
            batches[name] = block(data, 64, seed + j * 100, spec)
            print(name, len(batches[name]), flush=True)
    blob = json.dumps(batches, sort_keys=True, separators=(",", ":")).encode()
    (folder / (tag + "-data.json")).write_bytes(blob)
    results = report(batches)
    put(dest, dict(pins=pins, digest=sha256(blob).hexdigest(), **results))
    print(results["approvals"], results["stress"])


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "folds.json", collection())
        put(HERE / "lock.json", seal())
        print(collection())
    else:
        run(Path(sys.argv[2]), sys.argv[1])
