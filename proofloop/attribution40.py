"""Post-hoc only. Re-evaluate the paid feature and decompose the gap to hindsight."""

from proofloop.moves40.blind import *
from proofloop.review40 import count


def part(tag):
    f = policies()[0]
    result = []
    for batch in (0, 1):
        for k, rows in read(HOME40 / (tag + str(batch) + ".json")).items():
            _, off, flip = map(int, k.split("_"))
            for i, task, s in inputs40(tag, batch, bool(off), bool(flip)):
                p = play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    r = rows[4 * i + j]
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    paid = base(f, p, trip, fixed())[1]
                    assert len(paid) == r["prefix"]
                    features40 = extract(paid)
                    # The decision consumes only one pre-existing bit of the paid feature vector.
                    choice = 0 if features40.get("corners1", 0) else 1
                    assert (choice == 1) == (tag == "bbob")
                    result.append(
                        (
                            flip,
                            r["delta"]["c" + str(choice)],
                            r["delta"]["local"],
                            r["oracle"],
                        )
                    )
    return result


if __name__ == "__main__":
    assert freeze40() == read(HOME40 / "seal.json")
    with ProcessPoolExecutor(max_workers=5) as pool:
        records = list(pool.map(part, AREAS))
    data = {}
    for flip in (0, 1):
        z = [row for rs in records for row in rs if row[0] == flip]
        regret = Counter(str(a) + " to " + str(b) for _, _, a, b in z)
        data[str(flip)] = dict(simple=count(r[1] for r in z), oracle=regret)
        from proofloop.split40 import stratify

        assert data[str(flip)]["simple"] == stratify(flip)["pairs"]["simple"]
        print(data[str(flip)], flush=True)
    put(Path(__file__).with_name("attribution40.json"), data)
