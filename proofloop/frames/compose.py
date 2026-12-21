"""Reuse unary operations mined from local drafts on the exchangeable input block."""

from .canonical import *
import ast


def compose():
    zs = [transform(ops()[0], z) for z in histories()]
    trials = {}
    for name, entry in {**evidence(), **read(ROOT32 / "display.json")}.items():
        try:
            text = entry["text"].split("def ", 1)[1]
            fn = decode(entry["text"], text.split("(")[0].strip())
        except Exception:
            continue
        for node in ast.walk(fn):
            if (
                not isinstance(node, ast.Call)
                or not isinstance(node.func, ast.Name)
                or len(node.args) != 1
            ):
                continue
            op = node.func.id
            if op in trials or op == "range":
                continue
            program = "def display(z):\n    return " + op + "(z[:-1]) + z[-1:]"
            try:
                f = decode(program, "display")
                out = [transform(f, z) for z in zs]
                breaks = sum(
                    Counter(z) != Counter(a) or z[-1] != a[-1] for z, a in zip(zs, out)
                )
                drift = sum(
                    any(transform(f, permute(z, j)) != a for j in range(3))
                    for z, a in zip(zs, out)
                )
                result = dict(breaks=breaks, flips=drift)
            except Exception as e:
                result = dict(error=type(e).__name__)
            trials[op] = dict(source=name, program=program, test=result)
    valid = [k for k, v in trials.items() if v["test"] == dict(breaks=0, flips=0)]
    if not valid:
        raise ValueError("no exchangeable presentation")
    print(valid, trials[valid[0]], flush=True)
    put(ROOT32 / "composition.json", dict(trials=trials, chosen=valid[0]))


if __name__ == "__main__":
    compose()
