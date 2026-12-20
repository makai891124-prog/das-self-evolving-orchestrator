"""Bounded, receipt-driven proof search. No background worker or network."""
import argparse
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from .tasks import ROOT, digest, tasks
else:
    from tasks import ROOT, digest, tasks

LIMIT = 7
PRELUDE = (ROOT / "Prelude.lean").read_text(encoding="utf8")
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def canonical(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def compile_lean(source, key):
    proc = subprocess.run(["lean", "--stdin"], cwd=ROOT, encoding="utf8",
                          input=source, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=30, check=False)
    text = proc.stdout.strip()
    expected = f"'Evidence.tip{key}' does not depend on any axioms"
    if proc.returncode == 0 and text == expected:
        return "verified", text
    if proc.returncode == 0 and "depends on axioms" in text:
        return "axiom_veto", text[-300:]
    if proc.returncode == 0:
        return "unexpected_output", text[-300:]
    if "error:" not in text:
        raise RuntimeError(f"Lean infrastructure failure, exit={proc.returncode}")
    return "open_goal", text[:700]


def render(job, route):
    """Instantiate proof primitives from binder roles, never from problem IDs."""
    if route == "reflexivity":
        return "rfl"
    if job.numbers:
        var = job.numbers[0]
        gen = " generalizing " + " ".join(job.lists)
        split = " <;> ".join("cases " + v for v in job.lists)
        if route == "simplify":
            return f"induction {var}{gen} <;> {split} <;> simp only [{', '.join(job.ops)}, *]"
        head = (f"induction {var}{gen} with\n  | zero => rfl\n"
                f"  | succ n ih =>\n    {split} <;> ")
        hypothesis = "(ih" + " _" * len(job.lists) + ")"
    else:
        var = job.lists[0]
        if route == "simplify":
            return f"induction {var} <;> simp only [{', '.join(job.ops)}, *]"
        head = f"induction {var} with\n  | nil => rfl\n  | cons x xs ih =>\n    "
        if job.predicates:
            rw = " | ".join(f"rw [{op}]" for op in job.ops)
            head += f"repeat first | {rw}\n    cases h : {job.predicates[0]} x <;> "
        hypothesis = "ih"
    leaves = {"reuse": hypothesis, "lift": f"congrArg (List.cons _) {hypothesis}"}
    return head + "first | rfl" + "".join(" | exact " + leaves[x] for x in route.split("+"))


def source_for(job, route):
    return (f"{PRELUDE}\n{job.statement} := by\n  {render(job, route)}\n"
            f"#print axioms tip{job.key}\nend Evidence\n")


def repairs(route, verdict, diagnostic):
    """Create fresh hypotheses only after observing a changed proof obligation."""
    if verdict == "verified":
        return []
    if route == "reflexivity":
        return ["simplify"]
    if route == "simplify":
        # Block axiom-bearing simplification and try definitional computation.
        return ["lift", "reuse"] if verdict == "axiom_veto" else ["reuse", "lift"]
    if route in {"reuse", "lift"}:
        other = "reuse" if route == "lift" else "lift"
        if "case " in diagnostic or "unsolved goals" in diagnostic:
            return [other, "reuse+lift"]
        return [other]
    return []


def solve(job, memory, observe):
    prior = memory.get(job.shape)
    frontier = [prior] if prior else ["reflexivity"]
    sent, branches = set(), {}
    while frontier and len(sent) < LIMIT:
        route = frontier.pop(0)
        source = source_for(job, route)
        signature = digest(source)
        if signature in sent:
            continue
        sent.add(signature)
        verdict, detail = compile_lean(source, job.key)
        proposals = repairs(route, verdict, detail)
        # A leaf may fail on true and its alternative on false. Compose only
        # when the two kernel diagnostics expose complementary obligations.
        if verdict == "open_goal" and route in {"reuse", "lift"}:
            for value in ("false", "true"):
                if f"if {value} = true" in detail:
                    branches[value] = route
            if len(set(branches.values())) == 2:
                proposals.insert(0, "+".join(branches.values()))
        reason = "transfer" if prior and len(sent) == 1 else "repair" if len(sent) > 1 else "baseline"
        if verdict == "verified":
            memory[job.shape] = route
        elif reason == "transfer":
            # Stale experience is revoked, never a permanent exclusion of other tools.
            memory.pop(job.shape, None)
            proposals.append("reflexivity")
        observe(dict(key=job.key, shape=job.shape, attempt=len(sent), reason=reason,
                     route=route, verdict=verdict, detail=detail, proposals=proposals,
                     program_sha256=signature))
        if verdict == "verified":
            return route
        frontier = list(dict.fromkeys(frontier + proposals))
    return None


def run(out):
    out.mkdir(parents=True, exist_ok=False)
    jobs = list(tasks())
    memory, results, winners = {}, [], {}
    prev = "0" * 64
    with (out / "events.jsonl").open("w", encoding="utf8", newline="\n") as stream:
        for mode in ("transfer", "restart"):
            for job in jobs:
                events = []

                def observe(event):
                    nonlocal prev
                    event.update(mode=mode, previous=prev)
                    prev = digest(canonical(event))
                    event.update(hash=prev)
                    stream.write(canonical(event) + "\n")
                    stream.flush()
                    events.append(event)
                    print(mode, job.key, event["attempt"], event["reason"],
                          event["route"], event["verdict"], flush=True)

                route = solve(job, memory if mode == "transfer" else {}, observe)
                results.append(dict(key=job.key, mode=mode, verified=bool(route),
                                    calls=len(events), route=route))
                if route and mode == "transfer":
                    winners[job.key] = route
                    (out / f"tip{job.key}.lean").write_text(source_for(job, route), encoding="utf8")
    totals = {mode: {"solved": sum(r["verified"] for r in results if r["mode"] == mode),
                     "calls": sum(r["calls"] for r in results if r["mode"] == mode)}
              for mode in ("transfer", "restart")}
    summary = dict(totals=totals, results=results, event_head=prev, winners=winners,
                   stop="queue_drained", version=LEAN_COMMIT)
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf8")
    print("TOTAL", canonical(totals), "HEAD", prev)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf8") as stream:
            stream.write(f"Lean search results \n\n`{canonical(totals)}`\n\nEvent head `{prev}`\n")


def replay(out):
    """Reconstruct proof sources from the frozen inputs. Never execute receipt text."""
    jobs = list(tasks())
    report = json.loads((out / "summary.json").read_text(encoding="utf8"))
    head, verified = "0" * 64, {}
    for raw in (out / "events.jsonl").read_text(encoding="utf8").splitlines():
        event = json.loads(raw)
        expected = event.pop("hash")
        if event["previous"] != head or digest(canonical(event)) != expected:
            raise ValueError("event chain mismatch")
        head = expected
        if event["mode"] == "transfer" and event["verdict"] == "verified":
            verified[event["key"]] = event["program_sha256"]
    if head != report["event_head"] or set(verified) != {j.key for j in jobs}:
        raise ValueError("incomplete proof coverage or mismatched event head")
    for job in jobs:
        source = source_for(job, report["winners"][job.key])
        saved = (out / f"tip{job.key}.lean").read_text(encoding="utf8")
        if saved != source or digest(source) != verified[job.key]:
            raise ValueError("program mismatch")
        verdict, detail = compile_lean(source, job.key)
        print(detail, digest(source))
        if verdict != "verified":
            raise ValueError(f"replay failed on {job.key}")
    verdict, _ = compile_lean(source_for(jobs[0], "reflexivity"), jobs[0].key)
    if verdict != "open_goal":
        raise ValueError("negative control unexpectedly accepted")
    print("NEGATIVE CONTROL rejected. All submitted proof bodies independently replayed.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("mode", choices=["run", "replay"])
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True, timeout=20)
    print(version.strip())
    if "4.36.0" not in version or LEAN_COMMIT not in version:
        raise SystemExit("wrong verifier version")
    (run if args.mode == "run" else replay)(args.out)
