"""Descriptive sensitivity checks. This file is not part of either preregistration."""

from pathlib import Path
from hashlib import sha256
from .eligibility.propose import HERE, read, put, sys
from .eligibility.learn import arm, gain
from .boundary.assess import exact


def check(folder):
    result = {}
    for tag, file in [("r", "r"), ("p", "p"), ("final", "third")]:
        doc = read(HERE / (tag + ".json"))
        path = folder / (file + "-data.json")
        if sha256(path.read_bytes()).hexdigest() != doc["digest"]:
            raise ValueError("data drift")
        book = read(path)
        switches = []
        per_table = {}
        for key, rows in book.items():
            if len(rows) != 64:
                raise ValueError("unexpected number of runs")
            diff = [
                r["curves"][arm(r, "off")][2] - r["curves"]["knn"][2]
                for r in rows
                if arm(r, "on") == "knn"
            ]
            switches.extend(diff)
            per_table[key] = [len(diff), sum(diff)]
        changes = {
            k: gain(book, ["all", "field4"], k)
            for k in ["own", "knn", "on", "off", "both"]
        }
        assert [len(switches), sum(switches)] == [
            doc["censor"]["knn"][k] for k in ("routes", "net")
        ]
        result[tag] = dict(
            order=list(book),
            field4_gains=changes,
            switch=per_table,
            switch_counts=[
                sum(v > 0 for v in switches),
                switches.count(0),
                sum(v < 0 for v in switches),
            ],
            frequency_matched=[
                sum(exact(rows, "on") for rows in book.values()),
                31 * 384,
            ],
            net_approval=[
                sum(
                    all(sum(t["effects"][k]["gain"]) > 0 for k in t["effects"])
                    for t in doc["tests"]
                ),
                len(doc["tests"]),
            ],
        )
    return result


if __name__ == "__main__":
    d = check(Path(sys.argv[1]))
    put(HERE / "sensitivity.json", d)
    for tag, v in d.items():
        n, den = v["frequency_matched"]
        print(
            tag,
            v["switch_counts"],
            n / den / 1000,
            v["switch"],
            v["field4_gains"]["knn"],
        )
