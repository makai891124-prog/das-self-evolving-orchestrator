"""Two prospective panels, matched observation interventions and state-mediated follow-up."""

from .appeal import *
from ..mirror37 import Mirror
from sklearn.datasets import load_digits

DOMAINS = ("bits", "bbob", "cuts", "digits")
BASELINE = dict(names=["base"], timing={}, now={})
RT = v34.rt


class Glyph(RT.Bits):
    # Hidden binary image. Only Hamming distance to that image is returned.
    def __init__(self, i):
        image = digits().data[i]
        self.goal = [v >= 8 for v in image]
        self.d = 64
        self.reset()

    def reset(self):
        self.n = 0

    def buy(self, q):
        self.n += 1
        z = [v >= 0 for v in q]
        return sum(a != b for a, b in zip(z, self.goal)), [5 if v else -5 for v in z]

    def finish(self, paid):
        if self.n != 18 or len(paid) != 18:
            raise ValueError("glyph cost")
        return min(v for v, x in paid) / 64


@lru_cache(None)
def digits():
    return load_digits()


def inputs(tag, batch, random, flip):
    for i in range(dict(bits=25, bbob=24, cuts=4, digits=10)[tag]):
        for u in range(dict(bits=2, bbob=2, cuts=5, digits=3)[tag]):
            seed = (
                65110000
                + 1000000 * batch
                + 80000 * DOMAINS.index(tag)
                + 1000 * i
                + 100 * u
            )

            @lru_cache(None)
            def make(c):
                ins = 6020 + batch * 10 + 2 * u + c
                if tag == "digits":
                    rows = np.flatnonzero(digits().target == i)
                    return Glyph(rows[30 + batch * 10 + u * 2 + c])
                if tag == "bbob":
                    return RT.Black(i + 1, [6, 9][u], ins)
                if tag == "bits":
                    return RT.Bits(i + 1, [100, 225][u], ins)
                ns = [64, 100, 144, 196]
                d = ns[i]
                fns = [
                    lambda: nx.watts_strogatz_graph(
                        d, 6, 0.07 + 0.2 * batch, seed=seed + c
                    ),
                    lambda: nx.barabasi_albert_graph(d, 3 + batch, seed=seed + c),
                    lambda: nx.powerlaw_cluster_graph(
                        d, 4, 0.2 + 0.3 * batch, seed=seed + c
                    ),
                    lambda: nx.gnm_random_graph(d, d * (3 + batch), seed=seed + c),
                ]
                with override.object(nx, "unknown38", fns[i], create=True):
                    return RT.Cut("unknown38", seed + c)

            def task(c, t):
                obj = make(c)
                n = obj.d if tag != "bbob" else [6, 9][u]
                design = v34.choices(n, seed + t, random)
                if flip:
                    design = tuple(
                        [[-x for x in row] for row in block] for block in design
                    )
                    obj = Mirror(obj, True)
                return tag, str(i), random, obj, design, bool(t % 2)

            yield i, u, task


def trajectory(f, r, p, model):
    # Trace the actual online program. Capture its memory, including the last observation.
    log = []
    state = []
    buy = r[3].buy

    def take(q):
        y, x = buy(q)
        log.append((y, tuple(x)))
        return y, x

    def advance(*args):
        result = step(*args)
        state.append(result[0])
        return result

    with override.object(r[3], "buy", take), override.object(v37, "step", advance):
        val, k = v37.serve(f, r, p, model)
    if len(log) != 18 or len(state) != 17:
        raise ValueError("trace")
    y, x = log[-1]
    mem = step(f, rankvec(x), v34.scalar(y), 17, state[-1])[0]
    return val, mem, log


def physical(log, flip):
    return [(y, tuple(-v for v in x) if flip else x) for y, x in log[:14]]


def budget(f, task, p, t, phase, a, b, model):
    ref = dict(archive=a, v37=b)
    methods = (*v34.RIVALS,)
    for attempt in range(4):
        if attempt == 3 and phase != t:
            continue
        r = task(1, 11 + t + attempt * 5)
        if attempt in (1, 2):
            for name, solver in [("archive", BASELINE), ("v37", model)]:
                ref[name] = min(ref[name], v37.serve(f, r, p, solver)[0])
        for m in methods:
            v = v34.solve(m, r[3], r[5], r[2], r[4])[0]
            ref[m] = min(v, ref.get(m, v))
    return ref


def blocks(tag, batch, off, flip, prior, cfg, heads, model):
    f = policies()[0]
    groups = []
    prev = (0, 0, 0, 0)
    ledger = read(HOME / "appeals.json")["groups"]
    for i, u, task in inputs(tag, batch, off, flip):
        p = play(f, task(0, 0), None, 0, False)[0]
        observed = []
        calibration = []

        def compare(r, phase, t):
            a = trajectory(f, r, p, BASELINE)
            b = trajectory(f, r, p, model)
            if a[2][:14] != b[2][:14]:
                raise ValueError("different prefixes")
            key = i, u, phase, t
            check = physical(a[2], flip)
            if not flip:
                prior[key] = check
            elif prior[key] != check:
                raise ValueError("physical mismatch")
            return a, b

        for t in range(4):
            a, b = compare(task(0, t + 1), 0, t)
            observed.append(diff(b[0], a[0]))
            calibration.append(a[0] - b[0])
        # No target evaluation above. Freeze both the deployed and the shadow choices here.
        e = tuple(observed)
        d = decisions(e, prev, cfg, heads)
        d["controls"]["veto"] = veto(ledger, cfg, e, d["move"])
        prev = e
        out = []
        for t in range(4):
            r = task(1, t + 11)
            a, b = compare(r, 1, t)
            left, right = a[0], b[0]
            chosen = (left, right)[d["move"]]
            paid = budget(f, task, p, t, (i + u + batch) % 4, left, right, model)
            if t == 0:
                x = v34.plan(v34.prefix(r, p))["v31"]
                if left != v34.roll(f, r, p, ["", x, x])["loss"]:
                    raise ValueError("archive drift")
            # Identical downstream policy and task. Only the inherited state can change.
            next_r = task(1, t + 41)
            y, z = [v37.serve(f, next_r, m, BASELINE)[0] for m in [a[1], b[1]]]
            out.append(
                dict(
                    pair=diff(right, left),
                    path=int(a[2] != b[2]),
                    memory=int(a[1] != b[1]),
                    future=diff(z, y),
                    paid={k: diff(chosen, v) for k, v in paid.items()},
                    control={
                        k: diff(chosen, (left, right)[j])
                        for k, j in d["controls"].items()
                    },
                )
            )
        # Material effect of disclosure for this unit. Empty reports revert to the complete ledger.
        index = call(decode(cfg["masks"][0][2], "show"), e) or list(range(4))
        full = sum(calibration)
        partial = sum(calibration[j] for j in index)
        c = dict(
            net=int(sum(d["seen"]) > 0 >= sum(e)),
            amount=int(partial > 1e-9 and full <= 1e-9),
        )
        groups.append(dict(i=i, u=u, e=list(e), **d, outcomes=out, claims=c))
    return groups


def seal():
    assert seal37() == read(ROOT37 / "freeze.json")
    files = (
        list(HOME.glob("*.py"))
        + [
            HOME / (k + ".json")
            for k in (
                "programs",
                "rounds",
                "appeals",
                "heads",
                "chosen",
                "rewrites",
                "pressures",
                "advice",
            )
        ]
        + [
            HOME / "plan.md",
            SRC / "mirror37.py",
            ROOT37 / "freeze.json",
            ROOT37 / "audit/sensitivity.json",
        ]
        + [ROOT37 / (tag + ".json") for tag in TAGS]
    )
    return {
        p.relative_to(SRC)
        .as_posix(): sha256(p.read_bytes().replace(b"\r\n", b"\n"))
        .hexdigest()
        for p in sorted(files)
    }


def blind(tag):
    if seal() != read(HOME / "freeze.json"):
        raise ValueError("drift")
    cfg = read(HOME / "chosen.json")
    heads = read(HOME / "heads.json")
    model = read(ROOT37 / "weights.json")["snapshots"][-1]
    panels = {}
    for batch, off in product([0, 1], [False, True]):
        prior = {}
        for flip in [False] if tag == "bbob" else [False, True]:
            k = f"{batch}_{int(off)}_{int(flip)}"
            groups = blocks(tag, batch, off, flip, prior, cfg, heads, model)
            panels[k] = groups
            print(
                tag,
                k,
                len(groups),
                sum(g["move"] for g in groups),
                sum(g["alarm"] for g in groups),
                flush=True,
            )
    put(HOME / (tag + ".json"), panels)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HOME / "freeze.json", seal())
    else:
        blind(sys.argv[1])
