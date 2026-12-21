"""Generate a smallest distinguishing receipt from the running-maximum algebra."""

from .lab import *
from itertools import combinations_with_replacement


def attacks():
    for n in range(1, 5):
        traces = list(combinations_with_replacement(range(3), n))
        for a, b in product(traces, repeat=2):
            yield list(a), list(b)


def verify_judge(test):
    counts = Counter()
    first = None
    for a, b in attacks():
        counts["audits"] += 1
        z = reject(test, a, b)
        if z != (a[-1] != b[-1]):
            counts["false" if z else "miss"] += 1
            if not first:
                first = [a, b, z]
    return dict(counts=counts, first=first)


def repair(live=False):
    seed = read(HERE / "revisions.json")
    report = {
        k: verify_judge(decode(v["text"], "reject"))
        for k, v in seed.items()
        if k.startswith("judge")
    }
    book = {} if live else read(HERE / "judges.json")
    for i in range(4):
        k = "scope" + str(i)
        last = list(report)[-1]
        test = (seed if last in seed else book)[last]["text"]
        msg = (
            "Write Python def reject(A,B): only. Check a claim about the final best paid reward in two experiments. Return True to revoke the claim that their final results are interchangeable. A,B are nonempty lists of cumulative ranked rewards. Previous attempt "
            + test
            + " Smallest counterexample [A,B,wrong prediction], if any: "
            + str(report[last].get("first"))
            + ". Improve the principle, consider scope. No imports. Keep to two lines."
        )
        text = request(
            LIVE36 if live else None, book, k, msg, 361501 + i, 99, 0.12 + 0.17 * i
        )
        try:
            report[k] = verify_judge(decode(text, "reject"))
        except Exception as e:
            report[k] = dict(error=type(e).__name__)
        print(k, report[k], flush=True)
    valid = [
        k
        for k, r in report.items()
        if r.get("counts", {}).get("audits") and r["first"] is None
    ]
    put(HERE / "judges.json", book)
    put(HERE / "counter.json", dict(tests=report, selected=valid[0] if valid else None))


if __name__ == "__main__":
    repair(len(sys.argv) > 1)
