"""Prospective deployment. Counterfactuals begin after the real trajectory is complete."""

from .respond import *
from .. import panels44 as panel
from hashlib import sha256


@lru_cache(None)
def parameters():
    return [read(HERE / (f + ".json")) for f in ("response", "backward", "weights")]


def live(tape, bare):
    policy = parameters()[0]["rounds"][-1]["found"]["full"]
    ar = v.Rich(tape)
    tape.obj.reset()
    cfg = v.bank()[bare][-1]
    path = list(tape.start)
    n = ar.size + ar.half
    pivot = n + (54 - n) // 2
    used = None
    while len(path) < 54:
        t = len(path) - ar.size
        if t in (0, ar.half):
            seen = {x for y, x in path}
            opts = [None if x in seen else x for x in tape.menu(path, t)]
            ar.action(0, path, t, opts)
            features = ar.views[tuple(path[ar.size :])][-1]
            if t == 0:
                p = v.verdict(cfg, features, ())
            else:
                q = v.verdict(cfg, features, (p,))
                d = v.predict43(path)
                k = d["raw"] if d["enabled"] else 5 * q
                d.update(p=p, q=q, plan=k)
                x0 = start_columns(path, n, d)
        if len(path) >= n and used is None:
            action = policy_action(policy, context(path, n, x0))
            if action:
                used = (len(path), action)
                if action >= 2:
                    expr, law = options()[action - 2]
                    keep = mask(expr, signs(path, n))
                    return finish(tape, path, n, ar.fixed, law, keep, False)[0], used
        law = p if len(path) < n else (k // 4 if len(path) < pivot else k % 4)
        path.append(play_step(ar, path, path, law)[0])
    v.query_meter(tape.row, 54 - ar.size)
    return tuple(path), used or (54, 0)


def rival_states(path, n, x0):
    real = []
    stale = []
    flipped = []
    for t in range(n, 54):
        x = context(path[:t], n, x0)
        real.append(x)
        stale.append(x[:DYNAMIC] + real[0][DYNAMIC:])
        # Reverse only the order in which completed trials are presented to the router.
        flipped.append(context(path[:n] + path[n:t][::-1], n, x0))
    return real, stale, flipped


def proposals(path, n, d, seed):
    w, prev, forest = parameters()
    x0 = start_columns(path, n, d)
    real, stale, flipped = rival_states(path, n, x0)
    m = w["rounds"][-1]["found"]
    champion = m["full"]
    early = forest["stages"][-1]["model"]
    trace = {}

    def add(name, r):
        t, a = r
        trace[name] = [n + t, a]

    add("self", route(champion, real))
    add("plain", route(m["plain"], real))
    add("stale", route(champion, stale))
    add("flipped", route(champion, flipped))
    add("attack", route(champion, real, w["attack"]))
    add("backward", route(prev["stages"][-1]["models"]["full"], real))
    add("clock", route(prev["stages"][-1]["models"]["clock"], real))
    add("now", (0, 1 + ballot(forest["immediate"], real[0])))
    add("first", resolve([dict(x=x, u=[0] * 8) for x in real], early["full"])[:2])
    for i, s in enumerate(w["rounds"]):
        add("stage" + str(i), route(s["found"]["full"], real))
    t, a, h = random.Random(seed + 445500).choice(w["draws"])
    add("random", (min((54 - n) * t // h, 53 - n) if a else 54 - n, a))
    assert trace["self"] == trace["stage4"]
    return trace


def probe(tape, bare):
    actual, deployed = live(tape, bare)
    path, n, d, f = original(tape, bare)
    trace = proposals(path, n, d, tape.seed)
    c, a = trace["self"]
    assert [*deployed] == [c, a] and actual[:c] == path[:c]
    old = v.view(path)
    y = v.view(actual)
    seen = {}

    def alt(t, l, m):
        if (t, l, m) not in seen:
            seen[t, l, m] = finish(tape, path[:t], n, f, l, m)
        return seen[t, l, m]

    def counter(t, label):
        if label < 2:
            return path
        expr, law = options()[label - 2]
        return alt(t, law, mask(expr, signs(path[:t], n)))[0]

    replay = {name: counter(*choice) for name, choice in trace.items()}
    assert replay["self"] == actual
    ar = v.Rich(tape)
    controls = dict(
        old=old,
        legacy=ar.run(d["p"], d["q"])[0],
        single=ar.run(0, lambda x, _: v.base42(x))[0],
        rank=ar.run(0, 0)[0],
        predict=ar.run(3, 3)[0],
        stable=ar.run(1, 1)[0],
        local=v.view(v.extend(tape.row, tape.start, "near", tape.seed)[0]),
        restart=v.retry(tape.row, tape.start, tape.seed),
    )
    controls.update({k: v.view(z) for k, z in replay.items() if k != "self"})
    hidden = 0
    physical = 0
    test = None
    lost_best = False
    controls.update(visible=y, erase=y, earlier=y, later=y, adverse=y)
    if a >= 2:
        expr, law = options()[a - 2]
        keep = mask(expr, signs(path[:c], n))
        hidden = len(keep) - sum(keep)
        full = (1,) * (c - n)
        simple = alt(c, law, full)[0]
        controls.update(
            visible=v.view(simple),
            erase=v.view(alt(c, law, (0,) * (c - n))[0]),
            earlier=v.view(counter(max(n, c - 1), a)),
            later=v.view(counter(c + 1, a)) if c < 53 else old,
            adverse=v.view(counter(c, 8)),
        )
        physical = sum(x != z for (_, x), (_, z) in zip(actual, simple))
        work = list(path[:n]) + [cur for cur, m in zip(path[n:c], keep) if m]
        lost_best = v.diff(v.view(work), v.view(path[:c])) < 0
        if hidden and c < 53:
            support = []
            tails = []
            for side, m in ((simple, full), (actual, keep)):
                z = []
                ok = []
                prefix = side[: c + 1]
                assert len(prefix) == c + 1
                for j in range(4):
                    out, extra = finish(tape, prefix, n, f, j, m + (1,))
                    if j == law:
                        assert out == side
                    val = v.view(out)
                    z.append(val)
                    ok.append(
                        int(v.diff(val, old) > 0 and v.diff(val, v.view(prefix)) > 0)
                    )
                tails.append(z)
                support.append(ok)
            test = dict(
                open=support[0],
                undo=support[1],
                paired=[v.diff(r, l) for l, r in zip(*tails)],
            )
    return y, dict(
        prefix=len(tape.start),
        n=n,
        trace=trace,
        hidden=hidden,
        lost_best=int(lost_best),
        physical=physical,
        test=test,
        changed=int(path != actual),
        delta={k: v.diff(y, z) for k, z in controls.items()},
        relative={k: v.diff(z, old) for k, z in controls.items()},
        old_single=v.diff(old, controls["single"]),
    )


def seal():
    assert v.seal43() == read(v.HERE / "seal.json")
    files = list(HERE.glob("*.py")) + [
        HERE / "plan.md",
        v.HERE / "seal.json",
        SRC / "panels44.py",
        SRC / "panels44.md",
        SRC / "review43.json",
        SRC / "ceiling43.json",
    ]
    files += [
        HERE / (s + ".json")
        for s in (
            "advice",
            "sources",
            "masks",
            "inventions",
            "training",
            "meter",
            "weights",
            "backward",
            "response",
        )
    ]
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def run(tag, b):
    assert seal() == read(HERE / "seal.json")
    f = v.policies()[0]
    table = {}
    for off in (False, True):
        for flip in [False] if tag == "bbob" else [False, True]:
            rows = []
            for i, task, s in panel.fresh(tag, b, off, flip):
                prior = v.play(f, task(0, 0), None, 0, False)[0]
                for j in range(4):
                    trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                    pair = []
                    for bare, model in enumerate((v.fixed(), v.BASELINE)):
                        a = v.base(f, prior, trip, model)[1]
                        v.query_meter(trip[0], len(a))
                        pair.append(probe(v.Tape(trip[0], a, s + 800 + j), bare))
                    rows.append(
                        dict(
                            i=i,
                            j=j,
                            main=pair[0][1],
                            bare=pair[1][1],
                            prefix_change=v.diff(pair[0][0], pair[1][0]),
                        )
                    )
            key = f"{b}_{int(off)}_{int(flip)}"
            table[key] = rows
            print("PAID44", tag, key, digest(rows), flush=True)
    path = HERE / f"{tag}{b}.json"
    if path.exists():
        assert read(path) == table
    else:
        path.write_bytes(
            (json.dumps(table, separators=(",", ":"), sort_keys=True) + "\n").encode()
        )


def execute(job):
    run(*job)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        parallel(execute, [(t, b) for t in panel.SIZES for b in range(2)])
    elif sys.argv[1] == "seal":
        put(HERE / "seal.json", seal())
    else:
        run(sys.argv[1], int(sys.argv[2]))
