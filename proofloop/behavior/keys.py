"""Ask the local model for reusable observations of query identity."""

from .forge import *
import inspect, textwrap


def adapter(task):
    return textwrap.dedent(inspect.getsource(type(task).buy)).strip()


def key(fn, x):
    k = interpret(fn, x)
    if type(k) in (bool, int):
        return k
    if type(k) not in (list, tuple) or not all(type(a) in (bool, int) for a in k):
        raise ValueError("flat integer list needed")
    return tuple(k)


def trainset(tag, cache):
    rows = []
    f = policies()[0]
    for idx, (family, u, h, series, _) in enumerate(v34.fresh(tag, 0, False, cache)):
        if idx >= 10:
            break
        p = play(f, h, None, 0, True)[0]
        for r in [series[0][0], series[1][0]]:
            task = r[3]
            ref = rollout(f, r, p)
            tests = [rankvec(q) for q in ref["queries"]]
            for fn in v34.programs().values():
                tests.append(v34.vector(fn, tests[0]))
            trials = []
            task.reset()
            for x in tests:
                q = [v / 200 for v in x]
                y, seen = task.buy(q)
                trials.append((x, y, None if seen is q else rankvec(seen)))
            rows.append(trials)
    return adapter(task), rows


def assess(fn, groups):
    total = Counter()
    for group in groups:
        archive = {}
        for x, y, seen in group:
            k = key(fn, x)
            if k in archive:
                u, v, ret = archive[k]
                if x != u:
                    total.update(extra=1, bad=int(v != y or ret != seen))
            else:
                archive[k] = (x, y, seen)
    return [total["extra"], total["bad"]]


def create(cache, live=False):
    book = {} if live else read(ROOT / "keys.json")
    log = {}
    data = {tag: trainset(tag, cache) for tag in TAGS}
    for g in range(3):
        for j, (tag, (src, rows)) in enumerate(data.items()):
            k = tag + str(g)
            prior = [v for n, v in log.items() if n.startswith(tag)]
            recent = book.get(tag + str(g - 1), {}).get("text", "")
            prompt = (
                "Output only Python def key(x): returning a flat list of integers or an integer. Invent the most reusable cache key that is sound for this objective adapter. Input is a list of integer grid coordinates, same order and signs as the adapter input before scaling by a common positive divisor. Equal keys must give identical objective rewards for all instances, without using self or objective calls. Source: "
                + src
                + " Earlier program: "
                + recent[:220]
                + " Observations [additional hits, incorrect hits] "
                + str(prior)
                + ". Maximize hits without mistakes. Use comparisons, range, len, list comprehensions, if, min, max, abs. No imports, keywords in calls, lambda, float or division. Keep under 6 lines."
            )
            txt = request(
                LIVE if live else None,
                book,
                k,
                prompt,
                89212 + g * 4 + j,
                158,
                0.11 + 0.24 * g,
            )
            try:
                result = assess(decode(txt, "key"), rows)
            except Exception as e:
                result = "error " + type(e).__name__ + " " + str(e)[:60]
            log[k] = result
            print(k, result, flush=True)
    put(ROOT / "keys.json", book)
    put(ROOT / "trials.json", log)


if __name__ == "__main__":
    create(Path(sys.argv[1]), len(sys.argv) > 2)
