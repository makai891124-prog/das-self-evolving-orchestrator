"""Cross-version replay of the unchanged second lock. Compare ASTs, not printed parentheses."""
import ast
from hashlib import sha256
from pathlib import Path
import sys
from urllib.request import urlopen
from .field.heldout import TREE,URLS,read,signature,repair,test,series,tree_rows,get,lock


def replay(folder):
    if signature()!=read("freeze.json") or lock()!=get("freeze.json"):
        raise ValueError("code drift")
    for name,digest in get("blind.json")["hashes"].items():
        if sha256((folder/name).read_bytes()).hexdigest()!=digest:
            raise ValueError("first batch mismatch")
    expected=read("policy.json")
    actual=repair(folder)
    for k in ("choose","approve"):
        if ast.dump(ast.parse(actual[k]))!=ast.dump(ast.parse(expected[k])):
            raise ValueError("program changed")
        actual[k]=expected[k]
    if actual!=expected:
        raise ValueError("policy mismatch")
    results=read("second.json")
    for name,url in URLS.items():
        p=folder/name
        if not p.exists():
            with urlopen(url,timeout=60) as r:
                data=r.read(4000001)
            if sha256(data).hexdigest()!=results["hashes"][name]:
                raise ValueError("download mismatch")
            with p.open("xb") as f:
                f.write(data)
        data=p.read_bytes()
        if sha256(data).hexdigest()!=results["hashes"][name]:
            raise ValueError("second batch mismatch")
        key="order16" if name==TREE else p.stem
        rows=tree_rows(data) if name==TREE else series(data,key)
        if test(actual,list(rows))!=results["batches"][key]:
            raise ValueError("outcome drift")
        print("verified",key)


if __name__=="__main__":
    replay(Path(sys.argv[1]))
