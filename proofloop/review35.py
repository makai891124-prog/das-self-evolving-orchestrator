"""A count of agreements is always accompanied by the size of the test language."""

from .speed35 import *
from .account33 import total


def grade_all(entries):
    means = total([v["all"] for v in entries])
    return dict(point=means["point"], paid=means["paid"], n=means["n"])


def passes(item):
    return all(w > l for w, l, t in item["point"].values()) and all(
        w > l for z in item["paid"].values() for w, l, t in z.values()
    )


def main():
    if check35() != read(SRC / "speedseal35.json"):
        raise ValueError("changed")
    data = {t: read(ROOT / (t + ".json")) for t in TAGS}
    scores = {t: grade_all(list(d.values())) for t, d in data.items()}
    scores["all"] = grade_all([v for d in data.values() for v in d.values()])
    for k in data["bits"]:
        scores[k] = grade_all([v[k] for v in data.values()])
    verified = {}
    for name in ("old", "new"):
        archive = {
            t: (
                read(ROOT / ("history_" + t + ".json"))
                if name == "old"
                else {k: v["checks"] for k, v in d.items()}
            )
            for t, d in data.items()
        }
        words = {
            t: read(ROOT / (("oldwords_" if name == "old" else "words_") + t + ".json"))
            for t in TAGS
        }
        s = Counter()
        q = Counter()
        missed = Counter()
        for tag, d in archive.items():
            for k, v in d.items():
                st = v["stats"]
                s.update(st)
                u = words[tag][k]["stats"]
                q.update(u)
                assert st["same"] == u["n"] and st["revoked"] <= u["n"] - u["same"]
                for key in (
                    "direct",
                    "reverse",
                    "full",
                    "learned",
                    "key_only",
                    "order_only",
                    "adapter",
                ):
                    assert st[key + "_wrong"] == 0
                if st["short_wrong"]:
                    missed.update(k for k, b in v["votes"]["short"].items() if b)
        verified[name] = dict(
            single=s, closure=q, grade=votes(s), false_accept_panels=missed
        )
    assert verified["old"]["single"]["n"] == 2013 and scores["all"]["n"] == 3840
    second = {
        t: total(list(read(ROOT / ("speed_" + t + ".json")).values())) for t in TAGS
    }
    second["all"] = total(list(second.values()))
    result = dict(
        solver_pass=all(passes(v["all"]) for d in data.values() for v in d.values()),
        scores=scores,
        verified=verified,
        suffix=second,
    )
    put(SRC / "review35.json", result)
    print(result["solver_pass"], scores["all"]["point"], second["all"])


if __name__ == "__main__":
    main()
