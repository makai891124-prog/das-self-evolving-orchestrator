"""Factorial replay. Hold the target fixed under intervention removal and early settlement."""

from ..stream_route import *
from ..pare_transfer import derive
from ..scope import ask as v36ask
from .. import stream_route as stream
from ..behavior import blind as b35

ROOT37 = Path(__file__).parent
LIVE37 = Path("../local-model-receipts/options-v37")


def check():
    if stream.pin() != read(SRC / "stream_pin.json"):
        raise ValueError("ancestor drift")


def collect_pairs(tag, batch, off, cache, build):
    rules = derive(read(SRC / "pared_results.json")["records"])
    h, d = rules["horizon"], rules["length"]
    f = policies()[0]
    for family, u, history, groups, _ in build(tag, batch, off, cache):
        p = play(f, history, None, 0, True)[0]
        for j, k, r, a, b, _ in boundaries(f, p, groups[0], groups[1][1]):
            if a["states"][-1].paid != b["states"][-1].paid:
                continue
            s = next(cases(a, b), None)
            if not s:
                continue
            row = (f, r, *s)
            n = 3 - s[0]
            recipe = max(menu().values(), key=lambda z: len(z["words"][n - 1]))
            word = recipe["words"][n - 1]
            fn0 = edited(recipe["variant"])
            reduced = [w if rules["keep"] >> i & 1 else 0 for i, w in enumerate(word)]
            full = experiment(row, fn0, word)
            sub = experiment(row, fn0, reduced)
            assert d == len(word)
            target = full[0][-1] != full[1][-1]
            initial = sub[0][h - 1] != sub[1][h - 1]
            time = sub[0][-1] != sub[1][-1]
            action = full[0][h - 1] != full[1][h - 1]
            yield dict(
                loc=[family, u, j, k],
                n=n,
                grid=[int(v) for v in (initial, time, action, target)],
                sub=mask(*sub),
                full=mask(*full),
                ranks=order(sub[0][:h] + sub[1][:h]),
            )


def replay(tag, cache):
    check()
    report = {}
    for batch, off in product([12, 13], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        rows = list(collect_pairs(tag, batch, off, cache, source))
        c = Counter()
        for row in rows:
            i, t, a, y = row["grid"]
            c.update(
                ties=1,
                short_time_miss=int(i < y),
                short_time_false=int(i > y),
                full_time_miss=int(t < y),
                full_time_false=int(t > y),
            )
        ref = read(SRC / ("pared_" + tag + ".json"))["counts"][key]
        if any(ref[k] != v for k, v in c.items()):
            raise ValueError("receipt drift")
        report[key] = rows
        print(tag, key, c, flush=True)
    put(ROOT37 / ("prior_" + tag + ".json"), report)


def summary(data):
    c = Counter()
    for row in data:
        i, t, a, y = row["grid"]
        c.update(
            total=1,
            missing=int(y > i),
            false=int(i > y),
            time_wrong=int(y != t),
            action_wrong=int(y != a),
        )
        if y != i:
            c[
                (
                    ("either" if t == y else "action")
                    if a == y
                    else ("time" if t == y else "both")
                )
            ] += 1
        else:
            c.update(time_regress=int(t != y), action_regress=int(a != y))
    return c


if __name__ == "__main__":
    replay(sys.argv[1], Path(sys.argv[2]))
