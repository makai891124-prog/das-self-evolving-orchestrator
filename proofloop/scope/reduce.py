"""Reduce failed proposals, including proposals orphaned by a failed schedule."""

from .counter import *
from copy import deepcopy


def reduce_programs():
    seen = {}
    for file, role in [
        ("ideas", "reject"),
        ("revisions", "judge"),
        ("judges", "scope"),
    ]:
        for k, v in read(HERE / (file + ".json")).items():
            if not k.startswith(role):
                continue
            obj = decode(v["text"], "reject")
            for node in ast.walk(obj):
                if not isinstance(
                    node, (ast.BoolOp, ast.Compare, ast.Call, ast.UnaryOp)
                ):
                    continue
                text = ast.unparse(node)
                if text in seen:
                    continue
                candidate = deepcopy(obj)
                candidate.body = [ast.Return(node)]
                try:
                    r = verify_judge(candidate)
                except Exception as e:
                    r = dict(error=type(e).__name__)
                seen[text] = dict(origin=k, result=r)
    winners = [v for v, row in seen.items() if row["result"].get("first", "no") is None]
    selected = min(winners, key=len, default=None)
    print(len(seen), selected, seen.get(selected))
    put(HERE / "compiled.json", dict(selected=selected, all=seen))


if __name__ == "__main__":
    reduce_programs()
