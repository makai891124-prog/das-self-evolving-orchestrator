"""Post-test repair only. Every promotion requires independent, future evidence."""
from collections import deque
import json
from pathlib import Path
import re
import sys

if __package__:
    from . import challenge, loop
    from .tasks import ROOT, digest
else:
    import challenge, loop
    from tasks import ROOT, digest


def counterexample(offset):
    if type(offset) is not int or offset not in (0, 1):
        raise ValueError("unsupported conjecture")
    for size in range(5):
        z = list(range(size))
        for n in range(4):
            for y in range(4):
                left, right = z[y:][n+offset:], z[n:][y:]
                if left != right:
                    return dict(z=z, n=n, y=y, left=left, right=right)
    return None


def swap_path(start, goal):
    """Shortest path in the graph of adjacent transpositions."""
    start, goal = tuple(start), tuple(goal)
    if len(start) > 6 or sorted(start) != sorted(goal):
        return None
    seen, queue = {start}, deque([(start, [])])
    while queue:
        pos, history = queue.popleft()
        if pos == goal:
            return history
        for i in range(len(pos)-1):
            left, right = pos[i:i+2]
            nxt = pos[:i] + (right, left) + pos[i+2:]
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, history + [(left, right)]))


def candidates(job, diagnostics, allow_swap):
    # Mine a missing empty-list law from the simplified residual. The only
    # function and binder names placed in Lean come from the pinned grammar.
    if len(job.lists) == 2 and job.numbers and "pairUp" in job.ops:
        if any("⊢ [] = pairUp" in s and " []" in s for s in diagnostics):
            for pos in (0, 1):
                args = ["v", "([] : List b)"]
                if pos:
                    args.reverse()
                general = f"have edge (v : List a) : pairUp {' '.join(args)} = [] := by cases v <;> rfl"
                for variant in ("reuse", "lift"):
                    yield ("boundary", dict(empty_index=1-pos, leaf=variant),
                           general + "\n  " + loop.render(job, variant) + " | exact (edge _).symm")

    if not allow_swap or job.ops != ["omitN"]:
        return
    lhs, rhs = job.statement.split(" = ")
    left, right = [re.findall(r"\(omitN ([a-z][a-z0-9]*) ", term) for term in (lhs, rhs)]
    path = swap_path(left, right)
    if not path:
        return
    # Search two addition orientations and both constructor reductions.
    # A valid finite sample never suffices. The local auxiliary proof and
    # every rewrite must survive the same kernel and axiom audit as the goal.
    for order in ("i + j", "j + i"):
        for zero, succ in (("Nat.add_zero", "Nat.add_succ"), ("Nat.zero_add", "Nat.succ_add")):
            merge = (f"have merge (i j : Nat) (v : List a) : omitN i (omitN j v) = omitN ({order}) v := by\n"
                     "    induction j generalizing v with\n"
                     f"    | zero => rw [{zero}]; rfl\n"
                     "    | succ j ih =>\n"
                     f"      rw [{succ}]\n"
                     "      cases v with\n"
                     "      | nil => cases i <;> rfl\n"
                     "      | cons x xs => exact ih xs")
            commute = ("have swap (i j : Nat) (v : List a) : omitN i (omitN j v) = omitN j (omitN i v) := by\n"
                       "    rw [merge, merge, Nat.add_comm]")
            sequence = ", ".join(f"swap {x} {y}" for x, y in path)
            yield ("permutation", dict(order=order, reduction=succ, swaps=path),
                   f"{merge}\n  {commute}\n  rw [{sequence}]")


def promotion(metrics):
    learned = metrics["learned"]
    return ("eligible_for_review" if all(learned["solved"] > metrics[m]["solved"]
                                        and learned["calls"] <= metrics[m]["calls"]
                                        for m in ("direct", "restart")) else "reject")


def recover(base, out):
    summary = json.loads((base / "summary.json").read_text(encoding="utf8"))
    model = (ROOT / "proposals.json").read_text(encoding="utf8")
    raw = (base / "events.jsonl").read_text(encoding="utf8")
    head = "0" * 64
    events = []
    for line in raw.splitlines():
        event = json.loads(line)
        expected = event.pop("hash")
        if event["previous"] != head or digest(loop.canonical(event)) != expected:
            raise ValueError("corrupt receipt")
        head = expected
        events.append(event)
    if head != summary["event_head"]:
        raise ValueError("snapshot drift")
    fingerprint = digest(head + model + loop.canonical(summary) + "".join(
        (ROOT / f).read_text(encoding="utf8") for f in
        ["recover.py", "challenge.py", "tasks.py", "loop.py", "Prelude.lean", "holdout.json"]))
    receipt = out / "summary.json"
    if receipt.exists():
        completed = json.loads(receipt.read_text(encoding="utf8"))
        if completed.get("trigger") == fingerprint:
            print("DUPLICATE event, no new work", fingerprint)
            return
        raise ValueError("different event, choose a fresh evidence directory")
    out.mkdir(parents=True, exist_ok=False)
    issues = {r["key"] for r in summary["results"] if r["mode"] == "learned" and not r["verified"]}
    decision = promotion(summary["totals"])
    print("DECISION", decision, "residuals", sorted(issues))
    checked = []
    for p in json.loads(model)["proposals"]:
        if p["origin"] not in issues:
            continue
        verdict = dict(origin=p["origin"], verdict="no_new_claim")
        if p["kind"] == "swap":
            ce = counterexample(p["offset"])
            verdict.update(verdict="refuted" if ce else "requires_proof", counterexample=ce)
        print("PROPOSAL", loop.canonical(verdict))
        checked.append(verdict)
    allow = any(p["verdict"] == "requires_proof" for p in checked)
    trials, repaired, programs = [], {}, set()
    for job in challenge.load_test():
        if job.key not in issues:
            continue
        signals = [e["detail"] for e in events if e["key"] == job.key and e["mode"] == "learned"]
        for family, plan, body in candidates(job, signals, allow):
            source = (f"{loop.PRELUDE}\n{job.statement} := by\n  {body}\n"
                      f"#print axioms tip{job.key}\nend Evidence\n")
            sha = digest(source)
            if sha in programs:
                continue
            programs.add(sha)
            status, result = loop.compile_lean(source, job.key)
            trials.append(dict(key=job.key, family=family, plan=plan, program_sha256=sha,
                               verdict=status, detail=result))
            print("REPAIR", job.key, family, status, sha, flush=True)
            if status == "verified":
                path = out / f"tip{job.key}.lean"
                path.write_text(source, encoding="utf8")
                saved = path.read_text(encoding="utf8")
                if saved != source or loop.compile_lean(saved, job.key)[0] != "verified":
                    raise ValueError("repair replay mismatch")
                print(result)
                repaired[job.key] = sha
                break
    result = dict(trigger=fingerprint, source_head=head, prior_decision=decision,
                  post_test_only=True, proposals=checked, repaired=repaired,
                  unresolved=sorted(issues-set(repaired)), attempts=trials,
                  stop="no_remaining_work" if set(repaired) == issues else "grammar_exhausted")
    receipt.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf8")
    print("POSTTEST", len(repaired), "of", len(issues), "trigger", fingerprint)


if __name__ == "__main__":
    version = loop.subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True, timeout=20)
    if loop.LEAN_COMMIT not in version:
        raise SystemExit("unexpected verifier version")
    recover(*map(Path, sys.argv[1:]))
