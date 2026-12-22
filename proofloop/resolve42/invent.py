"""Model-proposed numerical observations, with executable feedback from development data."""

from .engine import *


def grid(folder):
    d = read(folder / "grid.json")
    assert digest(d) == read(HOME / "source.json")["sha"]
    return d


@lru_cache(100000)
def score(q, x):
    return max(-10000, min(10000, value41(q, x)))


def test(q, data):
    a = sorted(
        (score(q, tuple(r["init"])), int(np.sign(r["table"][3][3] - r["table"][1][1])))
        for r in data
    )
    total = sum(y for _, y in a)
    sep = left = 0
    for i, (x, y) in enumerate(a):
        left += y
        if 20 <= i < len(a) - 20 and a[i + 1][0] != x:
            sep = max(sep, abs(left) + abs(total - left) - abs(total))
    return dict(levels=len(set(x for x, y in a)), separation=sep)


def suggest(folder, live):
    dev = [r for r in grid(folder) if r["idx"][1] == 0]
    bank = {} if live else read(HOME / "proposals.json")
    history = []
    note = read(HOME / "advice.json")["critic1"]["answer"][:158]
    for t in range(6):
        feedback = (
            sorted(history, key=lambda r: -r.get("separation", -1))[:1] + history[-1:]
        )
        msg = (
            "Write def value(x): returning ONE small integer measuring when an optimizer should change its action ranking after paying for observations. Only input is x, a list of scaled integers (100 means one). Fields "
            + str(list(enumerate(FIELD)))
            + ". We measure separation of cases preferring raw loss prediction vs a learned action ranker by a threshold on this number. Earlier results "
            + json.dumps(feedback, sort_keys=True)
            + ". Prior suggestion: "
            + note
            + ". Propose a distinct simple expression, not a threshold. Use only literal integer indices, min max abs, + - *. At most 4 fields. Return Python only."
        )
        raw = request(
            LIVE if live else None,
            bank,
            "feature" + str(t),
            msg,
            740048 + t,
            152,
            0.22 + 0.1 * t,
        )
        try:
            q = ast.unparse(decode(raw, "value"))
            tree = ast.parse(q).body[0]
            if len(tree.body) != 1 or not isinstance(tree.body[0], ast.Return):
                raise ValueError("one return only")
            for v in ast.walk(tree.body[0]):
                if type(v) not in (
                    ast.Return,
                    ast.Name,
                    ast.Load,
                    ast.BinOp,
                    ast.Add,
                    ast.Sub,
                    ast.Mult,
                    ast.USub,
                    ast.UnaryOp,
                    ast.Call,
                    ast.Constant,
                    ast.Subscript,
                ):
                    raise ValueError("operator")
                if isinstance(v, ast.Subscript) and not (
                    type(v.slice) == ast.Constant
                    and type(v.slice.value) == int
                    and 0 <= v.slice.value < len(FIELD)
                ):
                    raise ValueError("index")
            entry = dict(rule=q, **test(q, dev))
        except Exception as e:
            entry = dict(rejected=raw[:145], reason=type(e).__name__)
        history.append(entry)
        print(t, entry, flush=True)
    accepted = list(dict.fromkeys(x["rule"] for x in history if x.get("levels", 0) > 1))
    put(HOME / "proposals.json", bank)
    put(HOME / "features.json", dict(history=history, accepted=accepted))


if __name__ == "__main__":
    suggest(Path(sys.argv[1]), len(sys.argv) > 2)
