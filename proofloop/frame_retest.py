"""Prospective replication of the upstream comparison repair. Keep platform outcomes immutable."""

from .frame_input import *
from .frames import tasks as tasks32
from unittest.mock import patch as override

OTHER = {
    "kroB100": "3a557f940e69c4e3ff519ab4c52c210b6a592d4c",
    "kroC100": "f7ea39a35e6e93d521abce93afbe932040edf403",
    "lin105": "8396c664e5d667152546b3ef703b1ab4fdf4e759",
    "rat99": "2a6bcce386ca85f21baec846628cd8907a98a785",
}
GRAPHS = (
    "petersen_graph",
    "cubical_graph",
    "truncated_tetrahedron_graph",
    "hoffman_singleton_graph",
)


def check():
    if lock() != read(ROOT32 / "freeze.json"):
        raise ValueError("v32 drift")
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in [
            ROOT32 / "freeze.json",
            Path(__file__),
            ROOT32.parent / "frame_input.py",
        ]
    }


def series32(tag, off, cache):
    if tag == "routes":
        with override.dict(tasks32.FILES, OTHER, clear=True):
            problems = list(tasks32.load_tours(cache))
    elif tag == "cuts":
        problems = [(g, None) for g in GRAPHS]
    else:
        problems = [(n, None) for n in (FIDS if tag == "bits" else range(1, 25))]
    for j, (k, pts) in enumerate(problems):
        for u in range(2 if tag in ("bits", "bbob") else 3):
            seed = 6100000 + 100000 * PANELS.index(tag) + 200 * j + 20 * u

            def task(change, seq):
                if tag == "cuts":
                    obj = Cut(k, seed + change)
                elif tag == "routes":
                    obj = Tour(pts, seed + change)
                elif tag == "bits":
                    obj = Bits(k, [64, 100][u], 111 + 2 * u + change)
                else:
                    obj = Black(k, [5, 10][u], 121 + 2 * u + change)
                dim = obj.d if tag != "bbob" else [5, 10][u]
                return (
                    tag,
                    str(k),
                    off,
                    obj,
                    choices(dim, seed + seq, off),
                    bool(seq % 2),
                )

            yield str(k), task(0, 0), [
                [task(change, t + 1) for t in range(4)] for change in (0, 1)
            ]


def repeat32(tag, cache):
    if check() != read(ROOT32.parent / "retest32.json") or tag not in PANELS:
        raise ValueError("wrong seal")
    f = policies()[0]
    variants = list(product((False, True), (0, 100000, -100000)))
    data = {}
    for off in [False, True]:
        counts = defaultdict(Counter)
        for family, h, series in series32(tag, off, cache):
            priors = {k: play(f, h, None, k[1], k[0])[0] for k in variants}
            for regime, episode in enumerate(series):
                for t, r in enumerate(episode):
                    trials = {k: play(f, r, priors[k], k[1], k[0]) for k in variants}
                    v = trials[True, 0]
                    z = trials[False, 0]
                    x = prefix(r, priors[False, 0])
                    a = plan(x)["v31"]
                    prev = roll(f, r, priors[False, 0], ["", a, a])["loss"]
                    near = solve("near", r[3], r[5], off, r[4])[0]
                    restart = solve(
                        "near",
                        r[3],
                        r[5],
                        off,
                        choices(
                            len(x[2]),
                            7340000 + PANELS.index(tag) * 10000 + counts["all"]["n"],
                            off,
                        ),
                    )[0]
                    for key in [
                        "all",
                        "shifted" if regime else "stable",
                        "family_" + family,
                    ]:
                        c = counts[key]
                        c["n"] += 1
                        for exact, label in ((True, "rank"), (False, "quantized")):
                            target = trials[exact, 0]
                            for idx, token in ((1, "choice"), (3, "queries")):
                                c[label + "_" + token] += int(
                                    any(
                                        trials[exact, j][idx] != target[idx]
                                        for j in [100000, -100000]
                                    )
                                )
                        c["altered"] += int(v[3] != z[3])
                        for name, item in [
                            ("old_input", z[2]),
                            ("v31", prev),
                            ("near", near),
                            ("paid", min(near, restart)),
                        ]:
                            c[name + "_" + str(diff(v[2], item))] += 1
                        # Rotate payment across every possible position of a four-task block.
                        for phase in range(4):
                            ref = min(near, restart) if t == phase else near
                            c["phase" + str(phase) + "_" + str(diff(v[2], ref))] += 1
        data[str(off)] = counts
        print(tag, off, counts["all"], flush=True)
    put(ROOT32.parent / ("rep32_" + tag + ".json"), data)


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(ROOT32.parent / "retest32.json", check())
    else:
        repeat32(sys.argv[1], Path(sys.argv[2]))
