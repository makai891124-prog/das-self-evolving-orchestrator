"""Learn a route table from replayed receipts. Freeze before any test statement."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys

if __package__:
    from . import loop
    from .tasks import ROOT, digest, tasks, translate
else:
    import loop
    from tasks import ROOT, digest, tasks, translate


def load_test():
    queue = json.loads((ROOT / "holdout.json").read_text(encoding="utf8"))
    if queue["points_weight"] != 0 or len(queue["tasks"]) != 4:
        raise ValueError("holdout manifest changed")
    seen = {j.statement.split(" ", 2)[2] for j in tasks()}
    for e in queue["tasks"]:
        if not re.fullmatch(r"(prod|isaplanner)/(prop|lemma)_[0-9]+\.smt2", e["path"]):
            raise ValueError("unexpected source path")
        raw = (ROOT / "challenge" / e["path"]).read_text(encoding="utf8")
        job = translate(e["key"], raw)
        signature = job.statement.split(" ", 2)[2]
        if digest(raw) != e["source_sha256"] or digest(job.statement) != e["statement_sha256"]:
            raise ValueError("test drift")
        if signature in seen:
            raise ValueError("duplicate statement")
        seen.add(signature)
        yield job


def fit(training, observe):
    # Counterfactual test on every training problem for every successful route.
    # No route text from a file is executable. Only reuse re-verified grammar terms.
    jobs = list(tasks())
    winners = json.loads((training / "summary.json").read_text(encoding="utf8"))["winners"]
    catalog = sorted(set(winners.values()))
    if not set(catalog) <= {"reflexivity", "simplify", "lift", "reuse", "reuse+lift", "lift+reuse"}:
        raise ValueError("invalid route")
    scores = defaultdict(Counter)
    conflicts = set()
    for job in jobs:
        by_route = {}
        for route in catalog:
            source = loop.source_for(job, route)
            verdict, detail = loop.compile_lean(source, job.key)
            observe(dict(mode="counterfactual", key=job.key, route=route,
                         program_sha256=digest(source), verdict=verdict, detail=detail))
            by_route[route] = verdict == "verified"
            if by_route[route]:
                scores[job.shape][route] += 1
        if not by_route[winners[job.key]]:
            raise ValueError("training winner failed fresh verification")
        if not all(by_route.values()):
            conflicts.add(job.shape)
    table = {shape: min(row, key=lambda r: (-row[r], len(r), r))
             for shape, row in scores.items()}
    return dict(table=table, support=dict(scores), catalog=catalog,
                disputed_shapes=sorted(conflicts))


def experiment(training, out):
    out.mkdir(parents=True, exist_ok=False)
    head = "0" * 64
    records = []

    def observe(event):
        nonlocal head
        event.update(previous=head)
        head = digest(loop.canonical(event))
        event.update(hash=head)
        records.append(event)
        stream.write(loop.canonical(event) + "\n")
        stream.flush()
        print(event["mode"], event["key"], event["route"], event["verdict"], flush=True)

    rows = []
    with (out / "events.jsonl").open("w", encoding="utf8", newline="\n") as stream:
        learned = fit(training, observe)
        frozen = loop.canonical(learned)
        (out / "policy.json").write_text(frozen + "\n", encoding="utf8")
        print("FROZEN", digest(frozen), frozen, flush=True)
        jobs = list(load_test())
        for job in jobs:
            for mode in ("learned", "restart", "direct"):
                # Each comparison starts with independent state, including cache.
                start = len(records)
                if mode == "direct":
                    route = "reuse+lift"
                    source = loop.source_for(job, route)
                    verdict, detail = loop.compile_lean(source, job.key)
                    observe(dict(key=job.key, mode=mode, route=route, detail=detail,
                                 verdict=verdict, program_sha256=digest(source)))
                    if verdict != "verified":
                        route = None
                else:
                    prior = learned["table"].copy() if mode == "learned" else {}
                    route = loop.solve(job, prior, lambda e: observe(dict(e, mode=mode)))
                rows.append(dict(mode=mode, key=job.key, calls=len(records)-start,
                                 route=route, verified=bool(route)))
                if route:
                    source = loop.source_for(job, route)
                    (out / f"{mode}_{job.key}.lean").write_text(source, encoding="utf8")
        if loop.canonical(learned) != frozen:
            raise ValueError("mutable test policy")
    totals = {m: {"solved": sum(r["verified"] for r in rows if r["mode"] == m),
                  "calls": sum(r["calls"] for r in rows if r["mode"] == m)}
              for m in ("learned", "restart", "direct", "counterfactual")}
    totals["counterfactual"] = {"calls": sum(r["mode"] == "counterfactual" for r in records)}
    summary = dict(totals=totals, results=rows, event_head=head, policy_sha256=digest(frozen))
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf8")
    print("CHALLENGE", loop.canonical(totals), "HEAD", head)


def replay(out):
    # No coverage claim for a blocked task. Cross-check every attempt, including misses.
    jobs = {j.key: j for j in [*tasks(), *load_test()]}
    summary = json.loads((out / "summary.json").read_text(encoding="utf8"))
    if digest((out / "policy.json").read_text(encoding="utf8").strip()) != summary["policy_sha256"]:
        raise ValueError("policy drift")
    head = "0" * 64
    runs = defaultdict(list)
    for line in (out / "events.jsonl").read_text(encoding="utf8").splitlines():
        event = json.loads(line)
        saved = event.pop("hash")
        if event["previous"] != head or saved != digest(loop.canonical(event)):
            raise ValueError("corrupt event")
        head = saved
        key, mode, route = event["key"], event["mode"], event["route"]
        source = loop.source_for(jobs[key], route)
        if digest(source) != event["program_sha256"]:
            raise ValueError("source mismatch")
        verdict, detail = loop.compile_lean(source, key)
        if verdict != event["verdict"]:
            raise ValueError("irreproducible verdict")
        if mode != "counterfactual":
            runs[mode, key].append(event)
            if verdict == "verified":
                if (out / f"{mode}_{key}.lean").read_text(encoding="utf8") != source:
                    raise ValueError("proof drift")
                print(mode, detail, digest(source))
    expected = {(m, j.key) for j in load_test() for m in ("learned", "restart", "direct")}
    if set(runs) != expected or head != summary["event_head"] or len(summary["results"]) != len(expected):
        raise ValueError("incomplete challenge")
    for row in summary["results"]:
        events = runs.pop((row["mode"], row["key"]))
        winner = events[-1]["route"] if events[-1]["verdict"] == "verified" else None
        if row["route"] != winner or row["calls"] != len(events) or row["verified"] != bool(winner):
            raise ValueError("misreported trial")
    for m in ("learned", "restart", "direct"):
        rows = [r for r in summary["results"] if r["mode"] == m]
        if summary["totals"][m] != dict(calls=sum(r["calls"] for r in rows),
                                       solved=sum(r["verified"] for r in rows)):
            raise ValueError("misreported totals")
    print("Replayed all comparative verdicts", head)


if __name__ == "__main__":
    version = loop.subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True, timeout=20)
    if loop.LEAN_COMMIT not in version:
        raise SystemExit("wrong Lean version")
    if sys.argv[1] == "run":
        experiment(Path(sys.argv[2]), Path(sys.argv[3]))
    elif sys.argv[1] == "replay":
        replay(Path(sys.argv[2]))
    else:
        raise SystemExit("expected run or replay")
