"""Local acquisition on unresolved experience pairs. No outcome, receipt identifier or postmortem is a sensor."""

import json
import re
import sys
from pathlib import Path
from .reobserve.sensors import acquire


def statement(s):
    s = re.sub(r"(?m)--.*", "", s)
    s = re.sub(r"\b(?:theorem|def|lemma|abbrev)\s+[^\s(:]+", "decl", s)
    return " ".join(s.split())


def episode(card):
    # Only execution settings which precede solver dispatch can enter this field.
    return " ".join(
        sorted(k for k in card["tags"] if k in ("frozen", "diagnostic-only"))
    )


def diagnose(cards, pairs, lookup):
    requested = []
    observations = []
    for i, j in pairs:
        pair = []
        for k in (i, j):
            c = cards[k]
            raw = c["lean_statement"]
            if not raw:
                if k not in requested:
                    requested.append(k)
                raw = lookup(c["problem_id"])
            pair.append(
                dict(s=list(statement(raw).encode()), p=list(episode(c).encode()))
            )
        observations.append(pair)
    # Missing statements are unknown, never a mathematical distinction.
    eligible = [i for i, p in enumerate(observations) if all(z["s"] for z in p)]

    def trial(drop):
        if not eligible:
            return []
        subset = [
            [
                {k: ([] if k == drop else v) for k, v in item.items()}
                for item in observations[i]
            ]
            for i in eligible
        ]
        if drop == "s":
            # Keep a common inert value to allow the settings-only probe to run.
            for pair in subset:
                for side in pair:
                    side["s"] = [0]
        r = acquire(subset)
        return [dict(q, rows=pairs[eligible[q["pair"]]]) for q in r["trace"]]

    return dict(
        requested=requested,
        complete=len(eligible),
        pairs=len(pairs),
        full=trial(None),
        without_statement=trial("s"),
        without_settings=trial("p"),
    )


def main(previous, ledger, sidecar, dest):
    from orchestrator.gap_contour_transfer_engine import verify_ledger_integrity

    if not verify_ledger_integrity(ledger)["valid"]:
        raise ValueError("invalid chain")
    cards = [json.loads(s) for s in ledger.read_text("utf8").splitlines()]
    old = json.loads(previous.read_bytes())
    if len(cards) < len(old["rows"]):
        raise ValueError("truncated history")
    for c, r in zip(cards, old["rows"]):
        if c["entry_hash"] != r["receipt"]:
            raise ValueError("reordered history")
    pairs = [[i, j] for i, j, _ in old["conflicts"] if i < 90 and j < 90]
    data = json.loads(sidecar.read_bytes())
    result = diagnose(cards, pairs, lambda k: data.get(k, ""))
    with dest.open("x", encoding="utf8") as f:
        json.dump(result, f, indent=2)
    print("requests", len(result["requested"]), "observations", len(result["full"]))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
