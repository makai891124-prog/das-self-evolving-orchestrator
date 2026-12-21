"""Cold paired continuation trials and a disjoint temporal challenge."""

from .train import *


def challenge(w, i, j):
    f, r, pos = w["f"], w["r"], w["pos"]
    if pos >= 2:
        return None
    values = []
    for side, s in enumerate((w["x"], w["y"])):
        task = r[3]
        task.reset()
        m = [s.point, s.ceiling]
        best = s.paid
        q = w["qs"][side][i]
        for t in range(pos + 1, 4):
            if t == pos + 2:
                q = perturb(j, q, 4 - t)
            z, p = task.buy(q)
            best = max(best, -z)
            m, q = advance(f, 14 + t, m, -z, p)
        values.append(best)
    return values


def votes(stats):
    a = stats["short"]
    return {
        label: {
            k: grade(
                fn, [stats["n"], stats[label + "_wrong"], stats[label], stats["direct"]]
            )
            for k, fn in models("grade").items()
        }
        for label in ("short", "learned", "direct", "key_only")
    }


def examine(cases, study, clock=None):
    menu = study["menu"]
    order1 = menu["order"]
    short = menu["subset"]
    original = list(actions())
    seen = Counter()
    # Raw comparison always covers all continuations. Both cheap verifiers can return on one witness.
    schemes = {
        "full": (original, "memo", False),
        "direct": (original, "memo", True),
        "reverse": (original[::-1], "memo", True),
        "key_only": (original, "model", True),
        "order_only": (order1, "memo", True),
        "learned": (order1, "model", True),
        "adapter": (order1, "adapter", True),
        "short": (short, "model", True),
    }
    examples = {}
    signatures = Counter()
    for loc, w in cases:
        a, b = w["seq"]
        mask = encode(w)
        truth = not mask
        if truth != equal(models("equal")[study["rule"]], a, b):
            raise ValueError("compiled verdict")
        seen.update(
            n=1,
            raw=w["bill"],
            tie=int(a[0] == b[0]),
            first5=int(a[:5] == b[:5]),
            first8=int(a[:8] == b[:8]),
            same=int(truth),
            active=int(truth and len(set(a)) > 1),
            same_best=int(max(a) == max(b)),
            same_order=int(order(a) == order(b)),
            swap=int(sorted(a) == sorted(b) and a != b),
            no_shared_best=int(
                not any(x == max(a) and y == max(b) for x, y in zip(a, b))
            ),
        )
        if w["x"].point == w["y"].point:
            raise ValueError("point convergence")
        signatures[str(mask)] += 1

        def example(k, extra=None):
            if k not in examples:
                examples[k] = dict(
                    case=loc, step=w["pos"], ranks=order(a + b + (extra or []))
                )

        if truth and len(set(a)) > 1:
            example("active")
        if a[0] == b[0] and mask:
            example("default_break")
        # Rotate timings to avoid giving one method a consistent first position.
        keys = list(schemes)
        h = seen["n"] % len(keys)
        for k in keys[h:] + keys[:h]:
            start = perf_counter_ns()
            eq, calls, ans = charges(w, *schemes[k])
            if clock is not None:
                clock[k] += perf_counter_ns() - start
            for p, seq in zip(ans, (a, b)):
                if p != [seq[original.index(k2)] for k2 in schemes[k][0][: len(p)]]:
                    raise ValueError("cache drift")
            seen[k] += calls
            seen[k + "_wrong"] += int(eq != truth)
            if eq != truth:
                example(k + "_wrong")
        # Unseen action words. Choose the letters from training, never from the case.
        if truth and w["pos"] < 2:
            seen["extended"] += 1
            broken = False
            for i, j in product(order1[:3], repeat=2):
                ext = challenge(w, i, j)
                seen["extension_calls"] += 2 * (3 - w["pos"])
                if ext[0] != ext[1]:
                    if not broken:
                        example("break_" + i + "_" + j, ext)
                    broken = True
            seen["revoked"] += int(broken)
    return dict(stats=seen, patterns=signatures, examples=examples, votes=votes(seen))


def repeat(tag, cache):
    study = read(ROOT / "choice.json")
    rec = {}
    for batch, off in product([0, 1], [False, True]):
        name = str(batch) + ("_random" if off else "_halton")
        chosen = study["by_domain"][tag]["selected"]
        rec[name] = examine(oldcases(tag, cache, batch, off, chosen), study)
        if (
            rec[name]["stats"]["n"]
            != read(ROOT / ("prior_" + tag + ".json"))[name]["eligible"]
        ):
            raise ValueError("scope drift")
        print(tag, name, rec[name]["stats"]["same"], flush=True)
    put(ROOT / ("history_" + tag + ".json"), rec)


if __name__ == "__main__":
    repeat(sys.argv[1], Path(sys.argv[2]))
