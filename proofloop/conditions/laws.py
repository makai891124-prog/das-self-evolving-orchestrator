"""Ask the model to revise the validation protocol after abstention. Archive rejected rules."""

from .learn import *


def count3(v):
    return v.count(1), v.count(-1), v.count(0)


def learn_laws(folder=None, restart=False):
    src = "episode.json" if restart else "combined.json"
    rr = rows()
    early = read(ROOT31 / "learned.json")
    presets = {
        k: v
        for k, v in early["policies"].items()
        if k in ("learned", "no_check", "menu")
    }
    values = {
        k: tuple(value(k, r["x"]) for r in rr)
        for k in bank()
        if bank()[k][0] != "check"
    }
    ex = []
    for k in presets["no_check"]["keys"]:
        for label in sorted(set(values[k])):
            e = {}
            for world in ["stable", "shifted"]:
                part = [
                    r
                    for i, r in enumerate(rr)
                    if values[k][i] == label and r["world"] == world
                ]
                e[world] = [
                    count3([diff(r["loss"][a], r["loss"][r["base"]]) for r in part])
                    for a in range(4)
                ]
            ex.append(e)
    saved = {} if folder else read(ROOT31 / src)
    failure = None
    history = {}
    accepts = {}
    for n in range(17 if restart else 11):
        prompt = (
            "Our previous check demanded wins in both settings. Leaves accepted "
            + str(len(presets["learned"]["leaves"]))
            + ". Actual training comparisons against incumbent for 4 actions by group: "
            + str(ex)
            + ". Invent a new protocol deciding when to risk replacing it despite opportunity costs or harm. Write ONLY def allow(A,B): receiving A=[wins,losses,ties] in the stable setting, B=[wins,losses,ties] in the altered setting, for ONE candidate action. Nonnegative integer counts. Return a bool. Use no imports, methods, division, floats, or hard-coded case counts. Design your own tradeoff. Previous attempts and held-domain performance vs incumbent: "
            + str(list(history.values())[-2:])[-850:]
        )
        name = "law" + str(n)
        if n >= 6:
            prompt += (
                "\nFailure witness from control generator: "
                + str(failure)
                + ". The same action is compared to the incumbent in each panel. A and B are two settings, NOT two strategies. Avoid decimals. Check your protocol on extreme cases."
            )
        if n >= 11 and not accepts:
            prompt = (
                "Write a Python function def allow(A,B): returning a boolean. For an experimental decision to replace an old one, A is [number better, number worse, ties] seen on stable trials. B is [number better, number worse, ties] on shifted trials. Higher evidence of improvement should support acceptance. Invent a criterion for the OVERALL decision from these trials. Both arrays count outcomes relative to incumbent. Do not compare environments against each other. Use only integers and basic arithmetic, no division, no imports. Return only code. Prior test failure "
                + str(failure)
            )
        cached = 11 if restart else 6
        source = (
            read(ROOT31 / ("combined.json" if restart else "laws.json"))
            if n < cached and folder
            else saved
        )
        raw = request(
            None if n < cached else folder,
            source,
            name,
            prompt,
            37300 + n,
            236,
            0.23 + 0.1 * min(n, 5),
        )
        saved[name] = source[name]
        try:
            fn = decode(raw, "allow")

            @lru_cache(None)
            def test(a, b):
                v = interpret(fn, list(a), list(b))
                if type(v) != bool:
                    raise ValueError("nonboolean")
                return v

            def allow(a, b):
                return test(count3(a), count3(b))

            for e in ex:
                for z in [*e.values()]:
                    for w, l, t in z:
                        size = w + l + t
                        if not size:
                            continue
                        for i in range(3):
                            c = tuple(size * int(j == i) for j in range(3))
                            if test(c, c) != (i == 0):
                                failure = dict(A=c, B=c, required=i == 0, actual=i != 0)
                                raise ValueError("unanimous or tie control")
            score = []
            for keys, menu, _ in candidates(rr, values, [name]):
                cv = {}
                for tag in sorted(set(r["domain"] for r in rr)):
                    train = [i for i, r in enumerate(rr) if r["domain"] != tag]
                    m = fit(rr, values, train, keys, menu, name, allow)
                    delta = []
                    for i, r in enumerate(rr):
                        if r["domain"] != tag:
                            continue
                        a = m["leaves"].get(signature(values, i, keys), r["base"])
                        delta.append(diff(r["loss"][a], r["loss"][r["base"]]))
                    cv[tag] = count3(delta)
                rates = [(w - l) / (w + l + t) for w, l, t in cv.values()]
                score.append(
                    dict(
                        keys=keys,
                        menu=menu,
                        cv=cv,
                        avg=round(mean(rates), 7),
                        worst=round(min(rates), 7),
                    )
                )
            best = min(
                score,
                key=lambda p: (
                    -p["avg"],
                    -p["worst"],
                    len(p["keys"]),
                    not p["menu"],
                    str(p["keys"]),
                ),
            )
            policy = fit(
                rr, values, range(len(rr)), best["keys"], best["menu"], name, allow
            )
            outcome = dict(best=best, policy=policy)
            accepts[name] = outcome
        except Exception as e:
            outcome = dict(error=type(e).__name__ + " " + str(e)[:70])
        history[name] = dict(code=raw[:250], outcome=outcome)
        print(name, outcome, flush=True)
    ranked = sorted(
        accepts,
        key=lambda k: (
            -accepts[k]["best"]["avg"],
            -accepts[k]["best"]["worst"],
            len(accepts[k]["policy"]["keys"]),
            k,
        ),
    )
    chosen = accepts[ranked[0]]["policy"] if ranked else presets["learned"]
    put(ROOT31 / src, saved)
    put(
        ROOT31 / ("result.json" if restart else "combined_protocol.json"),
        dict(selected=chosen, ranked=ranked, observations=ex, attempts=history),
    )


if __name__ == "__main__":
    learn_laws()
    learn_laws(GPU if len(sys.argv) > 1 else None, True)
