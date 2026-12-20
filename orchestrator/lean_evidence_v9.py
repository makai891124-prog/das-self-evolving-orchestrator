"""Run the foreground proof experiment and append its distinct learning events."""
import json
from pathlib import Path

from proofloop import challenge, cycle
from proofloop.tasks import ROOT, tasks
from orchestrator import gap_contour_transfer_engine as ledger
from orchestrator import capability_problem_capturer as capturer


def cards(out):
    result = cycle.gate(out)
    held = cycle.read(out / "challenge/summary.json")
    dev = cycle.read(out / "summary.json")
    repair = cycle.read(out / "repair/summary.json")
    origins = {t["key"]: t["path"] for t in cycle.read(ROOT / "holdout.json")["tasks"]}
    catalog = {j.key: j for j in [*tasks(), *challenge.load_test()]}

    def make(key, phase, passed, route):
        job = catalog[key]
        source = origins.get(key, f"isaplanner/prop_{key}.smt2")
        pid = "TIP-" + source.removesuffix(".smt2").replace("/", "-")
        return dict(problem_id=pid, domain="math", desk="tip-" + source.split("/")[0],
                    title=source, description=job.statement, lean_statement=job.statement,
                    outcome="PROVED" if passed else "PARTIAL_CONTOUR",
                    obstruction_class="NONE" if passed else "MODEL_TACTIC_GAP",
                    gap_contour_diagnosis=f"{phase} / {source} / {route}",
                    minimal_missing_lemma="" if passed else "Induction leaves residual goals.",
                    reusable_insight=(f"Lean 4.36.0 zero-axiom replay, {route}."
                                      if passed else "Preserve the miss before any diagnostic repair."),
                    tags=["lean", "induction", job.shape, phase, "tip"])

    for group, mode, phase in [(dev, "transfer", "development"), (held, "learned", "frozen")]:
        for row in group["results"]:
            if row["mode"] == mode:
                yield make(row["key"], phase, row["verified"], row["route"] or "exhausted")
    for trial in repair["attempts"]:
        if trial["verdict"] == "verified" and trial["key"] in result["post_test_repairs"]:
            yield make(trial["key"], "diagnostic-only", True, trial["family"])


def main():
    home = ROOT.parent
    ledger_path = home / "datasets/problem_contour_ledger_v1.jsonl"
    if not ledger.verify_ledger_integrity(ledger_path)["valid"]:
        raise ValueError("pre-existing contour ledger is inconsistent")
    out = cycle.run(home / "results/lean_evidence_v9")
    receipt = out.parent / f"{out.name}.cards.json"
    content = dict(event=out.name, contour_cards=list(cards(out)))
    if receipt.exists() and cycle.read(receipt) != content:
        raise ValueError("refusing to overwrite existing cards")
    if not receipt.exists():
        with receipt.open("x", encoding="utf8") as stream:
            json.dump(content, stream, indent=2, ensure_ascii=False)
            stream.write("\n")
    ingested = ledger.ingest_external_contour_receipt(
        ledger_path, receipt, default_domain="math", evidence_label=receipt.relative_to(home).as_posix())
    print(json.dumps(ingested))
    if not ingested["integrity"]["valid"]:
        raise ValueError("ledger verification failed")
    if ingested["newly_appended"]:
        if ledger.main() or capturer.main():
            raise ValueError("unable to update the capability queue")


if __name__ == "__main__":
    main()
