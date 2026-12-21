"""After opening the panels, compare against the older router-aware control."""

from .refine_cost import *
from .renew_paths import MAP, examples, edit


def splits(groups, j, off, cap):
    # As in v22, a change to the actor is distinguished from a change to the mask.
    for n, key, p, tail in examples(
        list(e.routes(e.bank(groups[int(off)], j, off, cap)))
    ):
        yield "actor", (MUTANT, key[1], key[2]), p, tail
        yield "partial", key, tuple(
            v // 2 if i < 6 else v for i, v in enumerate(p)
        ), tail
        yield "cold", key, edit(p, 255), tail
        yield "edit", key, edit(p, (n * 119 + 61) % 255), tail


def compare(cache, tag):
    groups = replay(cache, tag)
    stats = Counter()
    causes = Counter()
    for cap, j, off in product((False, True), (14, 23), (False, True)):
        alias = len(set(MAP[str((j, off))])) == 1
        routes = list(e.routes(e.bank(groups[int(off)], j, off, cap)))
        runs = [
            ("raw", (s, s, k), (0,) * 9, path) for s, k, _ in DESIGNS for path in routes
        ] + list(splits(groups, j, off, cap))
        for label, key, p, tail in runs:
            kind = "raw" if label == "raw" else "change"
            at = [None, None]
            for n, event in enumerate(tail):
                for i, m in enumerate(("+", "Y")):
                    if at[i] == None and query(m, key, p):
                        at[i] = n
                if None not in at:
                    break
                p = step(key, p, event)[0]
            old, new = [t if t != None else len(tail) for t in at]
            if alias:
                stats[kind + "_alias"] += 1
            if new < old:
                stats[kind + "_earlier"] += 1
                causes[
                    str(
                        (
                            j,
                            off,
                            cap,
                            SOURCES.index(key[0]),
                            SOURCES.index(key[1]),
                            key[2],
                            label,
                            *at,
                        )
                    )
                ] += 1
                if not alias:
                    stats[kind + "_earlier_beyond_alias"] += 1
            if old < new and not alias:
                stats[kind + "_later_beyond_alias"] += 1
    print(tag, stats, causes, flush=True)
    return dict(stats=stats, causes=causes)


if __name__ == "__main__":
    cache = Path(sys.argv[1])
    put(cache.parent / "aliases.json", {t: compare(cache, t) for t in NEW})
