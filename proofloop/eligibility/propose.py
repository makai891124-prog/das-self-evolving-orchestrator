"""Local model proposes tests, pairing rules and rejection criteria. No blind data."""

from pathlib import Path
from hashlib import sha256
from itertools import combinations
import json, sys
from ..boundary.ledger import HERE as PAST, read, put
from ..summit.program import parse, run

HERE = Path(__file__).resolve().parent
SYSTEM = "Design falsifiable experiments for a small search system. Output only the requested JSON array or one Python function. No imports or markdown. For Python use integers, lists, slicing, len sum min max sorted abs int bool any all range zip reversed, comparisons, //, + - *, list comprehensions, if and for only. No strings, fractions or division with /."
CATALOG = "Arms: own original, random, both old gravity, field0 field4 field10 local variants, knn neighbor tool, on old router, off retrained without tool. on selects one of knn field0 field10. off selects field0 or field4. You can replace one on action on ALL its occurrences, keeping others fixed. Every alternative gets the same six future queries."


def prior(folder):
    book = {}
    stats = []
    for tag, key in [("small", "small"), ("large", "large"), ("confirmation", "final")]:
        file = folder / (key + "-data.json")
        if (
            sha256(file.read_bytes()).hexdigest()
            != read(PAST / (tag + ".json"))["trace"]
        ):
            raise ValueError("receipt drift")
        rows = read(file)
        book.update(rows)
        use = [
            r for batch in rows.values() for r in batch if r["choices"]["on"] == "knn"
        ]
        d = [r["curves"][r["choices"]["off"]][2] - r["curves"]["knn"][2] for r in use]
        stats.append([len(use), sum(d), sum(v > 0 for v in d), sum(v < 0 for v in d)])
    hist = read(PAST / "restored.json")["ledger"]
    old = []
    for names in (list(hist)[:8], list(hist)[8:]):
        old.append(
            [
                sum(hist[k][v]["own"] - hist[k][v]["knn"] for k in names)
                for v in ("18", "12")
            ]
        )
    return book, dict(neighbor=stats, exposure=old)


def requests(info):
    return {
        "design": CATALOG
        + "\nInvent 4 informative interventions to try to refute past decisions. Output a JSON array of triples of strings [on_action_to_replace or all, replacement arm, competing arm to challenge]. Each item is one new policy against a comparator. Avoid trivial tests. No explanations.",
        "match": "Write def match(a,b): to return a boolean. May these two logged terminal outcomes enter a paired estimate of the effect of changing a policy on a specified 18-query search run? An individual row is [domain_id, direction, paid_history_id, future_environment_id, planned_queries, actual_queries, method_id, final_loss, row_id]. All integers. Same id for a history within a domain, not across domains. Account for the failures above. Avoid post-outcome filtering. Alternative policies may take identical actions.",
        "veto": "Write def veto(g): that returns True to overturn a proposed improvement claim, or False to endorse. g is the list of signed paired gains by domain, positive favors the proposal. Choose your own robust standard for transfer to a new domain. Guard against false confidence while permitting genuine progress, explain nothing.",
        "rival": "Write def rival(g): choose your own integer score for how demanding a comparison arm is, for selecting informative adversaries against a candidate. g is the list of signed paired gains by domain of candidate over comparison arm. Positive favors the candidate. Larger OUTPUT means a more challenging arm. Give a single integer. Account for domain disagreement.",
    }


ARMS = "own random both field0 field4 field10 knn on off".split()


def plans(text):
    val = json.loads(text[text.index("[") : text.rindex("]") + 1])
    return sorted(
        set(
            tuple(x)
            for x in val
            if type(x) == list
            and len(x) == 3
            and x[0] in ["all", "knn", "field0", "field10"]
            and x[1] in ARMS
            and x[2] in ARMS
            and x[1] != "on"
            and x[0] != x[1]
            and not (x[0] == "all" and x[1] == x[2])
        )
    )


def check(k, text):
    if k == "design":
        items = plans(text)
        return dict(valid=len(items), experiments=items)
    f = parse(text, k)
    if k == "match":
        a = [5, 1, 3, 1, 18, 18, 4, 734, 114]
        variants = [
            a[:i] + [v] + a[i + 1 :]
            for i, v in enumerate([4, -1, 7, 3, 12, 12, 5, 83, 117])
        ]
        variants += [a[:6] + [7, 123, 119], a[:4] + [12, 12, 7, 0, 120]]
        return dict(
            accepted_mutations=[i for i, b in enumerate(variants) if run(f, a, b)],
            both_censored=run(f, variants[-1], variants[-1]),
            complete=run(f, a, variants[-2]),
        )
    cases = [
        [0] * 6,
        [20] * 6,
        [-20] * 6,
        [310, -40, -30, -50, -10, -20],
        [7, 7, 9, 8, -1, 6],
        [-151, 2, 3, 4, 5, 7],
    ]
    r = [run(f, x) for x in cases]
    if k == "rival" and any(type(z) != int for z in r):
        raise ValueError("integer required")
    return dict(zero_positive_negative_outlier_mildcatastrophic=r)


def generate(folder, output=None):
    if output:
        from orchestrator.adapt_history import local_request

        output.mkdir(exist_ok=True, parents=True)
    book, info = prior(folder)
    cache = {} if output else read(HERE / "drafts.json")
    runs = {k: [] for k in requests(info)}
    for i in range(5):
        for j, (k, task) in enumerate(requests(info).items()):
            key = k + str(i)
            past = runs[k]
            feedback = ""
            if past:
                feedback = (
                    "\nPrior proposal: "
                    + past[-1][0][:490]
                    + "\nDiagnostics: "
                    + str(past[-1][1])[:430]
                    + ". Improve it. Challenge its assumptions or propose a different criterion."
                )
            message = (
                "Past full paired replay. On routes that selected knn, [n,net gain vs off,wins,losses] across 3 collections: "
                + str(info["neighbor"])
                + ". Earlier, net neighbor gain vs own on [chosen runs,omitted runs] with all branches completed: "
                + str(info["exposure"])
                + ". Omitting histories can change conclusions.\n"
                + task
                + feedback
            )
            args = (SYSTEM, message, 182004 + 4 * i + j, 310, 0.14 + 0.127 * i)
            digest = sha256(json.dumps(args).encode()).hexdigest()
            if output:
                path = output / (key + ".json")
                text = local_request(path, *args).replace("\r", "")
                cache[key] = dict(text=text, sha=digest, utc=read(path)["utc"])
            if cache[key]["sha"] != digest:
                raise ValueError("prompt changed " + key)
            text = cache[key]["text"]
            try:
                report = check(k, text)
            except Exception as e:
                report = {"error": type(e).__name__}
            past.append((text, report))
            if output:
                print(key, report, flush=True)
    if output:
        put(output / "drafts.json", cache)
    return runs


if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
