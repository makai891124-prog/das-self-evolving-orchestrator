"""Optional foreground model proposer on the local DAS portfolio. No model code runs."""
import json
from pathlib import Path
import sys

from .challenge import load_test
from .loop import PRELUDE
from .tasks import digest


def extract(job, text):
    # Send only normalized algebraic data to verification. Drop prose and generated code.
    target = job.statement.split(" : (", 1)[-1]
    for line in text.splitlines():
        if " = " not in line or "omitN" not in line:
            continue
        claim = line.split(" : ")[-1].removesuffix(" :=").strip()
        if claim.replace("(", "").replace(")", "") == target.replace("(", "").replace(")", ""):
            return {"kind": "restatement"}
        import re
        found = re.fullmatch(
            r"omitN (\(n \+ 1\)|n) \(omitN ([a-z]) ([a-z])\) = omitN \2 \(omitN n \3\)", claim)
        if found:
            return {"kind": "swap", "offset": int(found[1] != "n")}
    return {"kind": "unparsed"}


def propose(base, out):
    from orchestrator.adapt_history import local_request
    from orchestrator.agency_coder import WORK

    asset = json.loads((WORK / "coder_asset.json").read_text(encoding="utf8"))
    events = [json.loads(x) for x in (base / "events.jsonl").read_text(encoding="utf8").splitlines()]
    proposals = []
    for index, job in enumerate(load_test()):
        errors = [e for e in events if e["key"] == job.key and e["mode"] == "learned"]
        if not errors or any(e["verdict"] == "verified" for e in errors):
            continue
        context = PRELUDE + "\n" + job.statement + "\n" + "\n".join(
            e["detail"][:540] for e in errors if e["route"] in ["simplify", "reuse+lift"])
        prompt = ("The above Lean 4 induction search failed. What missing general identity would enable this proof? "
                  "Propose an algorithmic repair strategy in less than 120 words. Include one precise equation if possible. "
                  "No declarations, no axioms.")
        system = ("You are a local Lean 4 proof search researcher. Inspect failed proof goals. "
                  "You may propose a new reusable rule but cannot submit a proof.")
        text = local_request(base.parent / f"v9_model_{job.key}.json", system,
                             context + "\n" + prompt, 72700 + index, 300, .12)
        proposals.append(dict(origin=job.key, output_sha256=digest(text), **extract(job, text)))
    result = dict(model=asset["sage"]["hf_repo"], manifest=asset["manifest"],
                  weights_sha256=asset["weights"], proposals=proposals)
    with out.open("x", encoding="utf8") as f:
        json.dump(result, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    propose(*map(Path, sys.argv[1:]))
