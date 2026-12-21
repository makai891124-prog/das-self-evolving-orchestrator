"""Infer relevant time slots from deletion data, then test that reduced rule outside the selected failures."""

from .pare_words import *


def derive(records):
    effects = Counter()
    length = len(records[0]["masks"]).bit_length() - 1
    for row in records:
        table = row["masks"]
        assert 2**length == len(table)

        def outcome(k):
            return table[k] >> (length - 1)

        for i in range(length):
            if any(outcome(j) != outcome(j ^ (1 << i)) for j in range(1 << length)):
                effects[i] += 1
    keep = sum(1 << i for i in effects)
    horizon = next(
        k
        for k in range(1, length + 1)
        if all(
            all(
                ((v["masks"][j & keep] >> (k - 1)) & 1)
                == (v["masks"][j] >> (length - 1))
                for j in range(1 << length)
            )
            for v in records
        )
    )
    return dict(
        active={str(i + 1): v for i, v in sorted(effects.items())},
        keep=keep,
        horizon=horizon,
        length=length,
    )


def test_transfer(tag, cache):
    from .stream_route import source

    learned = derive(read(SRC / "pared_results.json")["records"])
    keep, h, d = [learned[k] for k in ("keep", "horizon", "length")]
    counts = {}
    log = {}
    f = policies()[0]
    for batch, off in product([12, 13], [False, True]):
        key = str(batch) + ("_random" if off else "_halton")
        c = Counter()
        for family, u, history, groups, _ in source(tag, batch, off, cache):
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
                assert len(word) == d
                fn0 = edited(recipe["variant"])
                reduced = [w if keep >> i & 1 else 0 for i, w in enumerate(word)]
                selected = [w for w in reduced if w]
                prefix = selected + [0] * (d - len(selected))
                post = experiment(row, fn0, word)
                observed = mask(*post)
                base = mask(*experiment(row, None, [0] * d))
                sub = mask(*experiment(row, fn0, reduced))
                early = mask(*experiment(row, fn0, prefix))
                target = bool(observed >> (d - 1))
                joint = (
                    target and not ((observed >> (n - 1)) & 1) and not (base >> (d - 1))
                )
                tests = {
                    "full_time": bool(sub >> (d - 1)),
                    "short_time": bool((sub >> (h - 1)) & 1),
                    "moved": bool(early >> (d - 1)),
                    "no_edit": bool(base >> (d - 1)),
                }
                c.update(ties=1, changed=int(target), interaction=int(joint))
                for label, value in tests.items():
                    c[label + "_miss"] += int(not value and target)
                    c[label + "_false"] += int(value and not target)
                    c[label + "_caught"] += int(joint and value)
                    if value != target and label not in log:
                        log[label] = dict(
                            key=key,
                            loc=[family, u, j, k],
                            n=n,
                            masks=[observed, base, sub, early],
                        )
        assert (
            c["ties"]
            == read(SRC / ("stream_" + tag + ".json"))[key]["initial"]["pairs"]
        )
        counts[key] = c
        print(tag, key, c["ties"], c["interaction"], flush=True)
    put(
        SRC / ("pared_" + tag + ".json"),
        dict(derived=learned, counts=counts, examples=log),
    )


if __name__ == "__main__":
    test_transfer(sys.argv[1], Path(sys.argv[2]))
