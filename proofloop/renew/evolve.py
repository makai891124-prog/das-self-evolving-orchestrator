"""Four generations. Persist untrusted proposals, counterexamples and accepted proofs."""

import sys, json
from .boxes import *
from ..horizon.evolve import request

SPACE = "State indices 0..8 are x,y (paid gains), a,b (counts), t,r (actual and masked clocks; 0 issues initial k), c,h (latched exits), d (domain). All nonnegative. A latched branch emits action zero forever. Every nonzero action could change a loss or cost contrast. Masked uses x=y=a=b=0."


def parse_list(z):
    v = json.loads(z.strip().strip(chr(96)).removeprefix("json").strip())
    if type(v) != list or any(type(i) != int for i in v):
        raise ValueError("list")
    return list(dict.fromkeys(v))


def test_plan(source, samples):
    bad = miss = hit = 0
    example = []
    try:
        for (key, p), n in samples.items():
            y = exact(key, p)
            b = prediction(source, p, key[2])
            hit += n * (b and y)
            bad += n * (b and not y)
            miss += n * (not b and y)
            if b != y and len(example) < 3:
                example.append([list(p) + [key[2]], int(y)])
    except Exception as exc:
        return dict(error=type(exc).__name__)
    return dict(unnecessary=bad, miss=miss, hit=hit, examples=example)


def develop(cache, folder):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    archive = {} if folder else read(HERE / "generation.json")
    previous = "704 of 1008 joint certificates saw a real change after clearing fields 0..7. In job 23 a changed masked reference manufactured early settlement."
    tests = [0, 255]
    orders = []
    population = {}
    samples = Counter()
    trace = []
    censuses = {}
    for gen, (tag, g, dates) in enumerate(histories(cache)):
        cases = list(examples(streams(g), dates))

        def ask(label, prompt, cap=200):
            return request(
                folder,
                archive,
                label + str(gen),
                SPACE + " " + previous + " " + prompt,
                221209 + gen * 217 + sum(map(ord, label)),
                cap,
                0.52,
            )

        actions = []
        try:
            z = parse_list(
                ask(
                    "experiment",
                    "Design up to twelve counterfactual resets most likely to isolate a missed interaction. Return JSON array of integer bitmasks 1..254. Bit with value 2**i clears field i; combine bits by addition.",
                )
            )
            actions = [m for m in z if 0 < m < 255][:12]
        except ValueError:
            pass
        tests = list(dict.fromkeys(tests + actions))
        try:
            o = parse_list(
                ask(
                    "erase",
                    "Design an order for attempting to erase state dependencies, least important first. Return one JSON permutation of 0..8.",
                )
            )
            if sorted(o) == list(range(9)) and o not in orders:
                orders.append(o)
        except ValueError:
            pass
        for name, goal in [
            ("conservative", "Cut unnecessary rechecks"),
            ("recall", "Avoid missing any valid rechecks"),
            ("rewrite", "Simplify or repair the best previous program"),
        ]:
            population[name + str(gen)] = ask(
                name,
                goal
                + ". Write def ask(x,y,a,b,t,r,c,h,d,k): returning 1 to request an immediate proof that both paths always use action 0, else 0 to defer. Unknown policy. Python function only, no bitwise ops.",
                250,
            )
        census_ = census(cases)
        censuses[tag] = census_
        # Select an untested minimal destructive intervention from the exhaustive challenger.
        prime = census_["prime"]
        discovered = sorted(
            (m for m in prime if m not in tests), key=lambda m: (-prime[m], m)
        )
        tests += discovered[:1]
        for _, key, p, tail in cases:
            for m in tests:
                q = edit(p, m)
                samples[key, q] += 1
                # One more paid observation is a separate revalidation opportunity.
                if not exact(key, q):
                    q = step(key, q, tail[0])[0]
                    samples[key, q] += 1
        # Counterexamples against the apparent progress. Keep both policies in the key.
        for route in e.routes(e.bank(g, 23, True)):
            a = list(states(route, MUTANT, 0))
            b = list(states(route, PRIOR[1], 0))
            for u, v in zip(a, b):
                p = list(snapshot(u))
                for ref, row in ((MUTANT, u), (PRIOR[1], v)):
                    p[7] = int(row[3])
                    samples[(MUTANT, ref, 0), tuple(p)] += 1
        reports = {key: test_plan(src, samples) for key, src in population.items()}
        ok = [k for k, v in reports.items() if "error" not in v]
        best = (
            min(
                ok,
                key=lambda k: (
                    reports[k]["miss"],
                    reports[k]["unnecessary"],
                    len(population[k]),
                    k,
                ),
            )
            if ok
            else None
        )
        detail = dict(
            tag=tag,
            actions=actions,
            isolated=[i for i in actions if i in prime],
            adversary=discovered[:1],
            orders=list(orders),
            n=sum(samples.values()),
            reports=reports,
            best=best,
        )
        trace.append(detail)
        previous = "Previously destructive minimal masks: " + str(dict(prime)) + ". "
        if best:
            previous += (
                "Current best "
                + population[best]
                + " results, examples [inputs,expected]: "
                + str(reports[best])
            )
        print(
            tag,
            census_["stats"],
            detail["isolated"],
            detail["adversary"],
            best,
            reports.get(best),
            flush=True,
        )
    if sum(z["stats"]["full"] for z in censuses.values()) != 704:
        raise ValueError("missing history")
    # Compare model and data-driven generalization orders. Minimize checked guard literals.
    weights = Counter()
    for z in censuses.values():
        for m, n in z["prime"].items():
            for i in range(8):
                weights[i] += n * ((m >> i) & 1)
    orders.append(sorted(range(9), key=weights.__getitem__))
    candidates = []
    for order in orders:
        book = train(samples, order)
        cost = sum(len(g) + 1 for gs in book.values() for g in gs)
        candidates.append((cost, list(book.items())))
    choice = min(range(len(orders)), key=lambda i: candidates[i][0])
    rows = candidates[choice][1]
    book = loadbook(rows)
    if any(match(book, k, p) != exact(k, p) for k, p in samples):
        raise ValueError("cache error")
    result = dict(
        trace=trace,
        tests=tests,
        orders=orders,
        costs=[c for c, _ in candidates],
        choice=choice,
        book=rows,
        scheduler=population.get(best),
        unique=len(samples),
    )
    print("guard costs", result["costs"], choice, len(rows), len(samples), flush=True)
    put(HERE / "generation.json", archive)
    put(HERE / "history.json", censuses)
    put(HERE / "model.json", result)


if __name__ == "__main__":
    develop(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
