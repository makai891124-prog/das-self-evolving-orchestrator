"""Append-only side index for a local ledger. Keep receipts, never modify historical vectors."""
from hashlib import sha256
import json
from itertools import combinations
from pathlib import Path
import re
import sys
from .observer.induction import get,parse,scalar

SEED="5696d238fdfd1c35d12358fad45813e58e89a5de5db50fec8d2c93540000e440"


def widths(text):
    s=re.sub(r"(?m)--.*","",text)
    s=re.sub(r"\b(?:theorem|lemma|def|abbrev)\s+[^\s(:]+","def",s)
    tokens=re.findall(r"[^\W\d]\w*|\d+|[^\s\w]",s)
    return [1 if tok.isalnum() or "_" in tok else len(tok.encode("utf8")) for tok in tokens]


def build(cards,sources):
    programs=get("programs.json")
    names=get("learned.json")["ledger"]["features"]
    fns=[parse(programs[k],"feature") for k in names]
    previous=get("records.json")
    same=len(cards)>=90 and cards[89]["entry_hash"]==SEED
    groups={}
    for i,c in enumerate(cards):
        s=c.get("lean_statement") or sources.get(c["problem_id"],"")
        full=widths(s)
        code=full[:100]
        source="original" if code else "unavailable"
        if same and i<90 and not code:
            code=previous[i]["code"]
            if code:
                source="archived prefix"
        vector=c["signature_vector"]
        dims=[scalar(f,code) for f in fns] if code else [None]*len(fns)
        key=(tuple(vector),*dims)
        yield dict(receipt=c["entry_hash"],original=vector,extra=dims,source=source,
                   tokens=full if full else None,
                   statement_sha256=sha256(s.encode()).hexdigest() if s else None,
                   group=groups.setdefault(key,len(groups)))


def audit(cards,rows):
    """Read labels only after assignment. Full source digests diagnose aliases, never form features."""
    issues=[]
    for (i,a),(j,b) in combinations(enumerate(rows),2):
        if a["group"]!=b["group"] or cards[i]["outcome"]==cards[j]["outcome"]:
            continue
        if not a["statement_sha256"] or not b["statement_sha256"]:
            tag="need_source"
        elif a["statement_sha256"]==b["statement_sha256"]:
            tag="same_statement_check_episode"
        elif a["tokens"]==b["tokens"]:
            tag="loss_in_tokenization"
        else:
            tag="loss_in_scalar_or_prefix"
        issues.append([i,j,tag])
    return issues


def main(ledger,target,sources):
    from orchestrator.gap_contour_transfer_engine import verify_ledger_integrity
    check=verify_ledger_integrity(ledger)
    if not check["valid"]:
        raise ValueError("ledger invalid")
    data=[json.loads(row) for row in ledger.read_text(encoding="utf8").splitlines()]
    if len(data)!=check["entries_checked"] or data[-1]["entry_hash"]!=check["head_hash"]:
        raise ValueError("stale snapshot")
    rows=list(build(data,sources))
    with target.open("x",encoding="utf8") as handle:
        json.dump({"chain":check,"rows":rows,"conflicts":audit(data,rows)},handle,indent=2)
    print("receipts",len(rows),"groups",len({r["group"] for r in rows}))


if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]),json.loads(Path(sys.argv[3]).read_bytes()) if len(sys.argv)>3 else {})
