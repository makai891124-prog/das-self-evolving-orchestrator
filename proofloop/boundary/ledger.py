"""Recover both reversals without treating truncated branches as negative examples."""

from pathlib import Path
from hashlib import sha256
from ..observe.journal import read, put
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "observe"


def replay(folder):
    summary = {}
    for key in ["r", "p"]:
        doc = read(OLD / (key + ".json"))
        path = folder / (key + "-episodes.json")
        if sha256(path.read_bytes()).hexdigest() != doc["trace"]:
            raise ValueError("old ledger changed")
        episodes = read(path)
        rows = [x for name in doc["order"] for x in episodes[name]]
        for arm in ("learned", "swap", "on_knn", "on_both", "final"):
            if [sum(x[arm][j] for x in rows) for j in (0, 1)] != doc["totals"][arm]:
                raise ValueError("ledger mismatch")
        omitted = [x for x in rows if x["learned"][1] == 12]
        if any(
            x["learned"] != x["on_knn"] or x["learned"] != x["on_both"] for x in omitted
        ):
            raise ValueError("prefix drift")
        summary[key] = dict(
            total=len(rows),
            unexposed=len(omitted),
            vs_swap=sum(x["swap"][0] - x["learned"][0] for x in rows),
            vs_equal=sum(x["final"][0] - x["learned"][0] for x in rows),
            vs_neighbor=sum(x["on_knn"][0] - x["learned"][0] for x in rows),
        )
    return summary


if __name__ == "__main__":
    s = replay(Path(sys.argv[1]))
    put(HERE / "ledger.json", s)
    print(s)
