"""Expose alternative contexts on development targets only, without importing the new panels."""

from ..resolve42.learn import *

REV = Path(__file__).parent
MORE = (
    "mass_corr",
    "best_mass",
    "mean_mass",
    "orientation",
    "top_contrast",
    "mass_range",
    "largest_jump",
    "near_share",
    "step_ratio",
    "concentration",
    "distance_corr",
    "far_jump",
    "score_pair",
    "tail_gap",
    "top_span",
    "scaled_jump",
)


def extra(a):
    # Use invariants to a global sign reversal. Keep the whole underlying archive.
    x = np.asarray([u for _, u in a], float) / 5
    y = np.array([z for z, _ in a], float)
    i = int(np.argmin(y))
    y = (y - y.min()) / max(1e-10, np.ptp(y))
    m = x.mean(axis=1)
    d = np.mean((x - x[i]) ** 2, axis=1)
    v = np.sort(y)
    gaps = np.diff(v)

    def corr(u):
        return np.mean((u - u.mean()) * (y - y.mean())) / max(1e-9, u.std() * y.std())

    def ratio(u):
        return np.median(u) / max(1e-8, np.max(u))

    c = corr(m)
    ix = np.argsort(y, kind="stable")
    z = [
        abs(c),
        abs(m[i]),
        abs(m.mean()),
        m[i] * c,
        abs(m[ix[:5]].mean() - m[ix[-5:]].mean()),
        np.ptp(m),
        gaps.max(),
        np.mean(d < 0.1),
        ratio(abs(np.diff(y))),
        np.mean(y),
        corr(d),
        np.mean(y > 0.6),
        np.mean(abs(np.diff(y)) < 0.02),
        v[-1] - v[-2],
        v[5],
        ratio(gaps),
    ]
    return np.rint(np.round(z, 6) * 100).astype(int).tolist()


class Rich(Arena):
    def action(self, law, a, t, opts):
        k = super().action(law, a, t, opts)
        if t in (0, self.half):
            s = tuple(a[self.size :])
            r = self.views[s]
            if len(r[-1]) == len(FIELD):
                self.views[s] = (*r[:-1], r[-1] + extra(a))
        return k


def measure(t, b, flip, bare):
    f = policies()[0]
    rows = []
    # Alternate the design by group. Both prefix controls always share the same design.
    for off in range(2):
        for i, task, s in fresh(t, b, bool(off), bool(flip)):
            if (i + b) % 2 != off:
                continue
            prior = play(f, task(0, 0), None, 0, False)[0]
            for j in range(4):
                trip = [task(j + 1, 11 + 5 * u + j) for u in range(2)]
                start = base(f, prior, trip, BASELINE if bare else fixed())[1]
                ar = Rich(Tape(trip[0], start, s + 800 + j))
                mid = []
                scores = []
                for u in range(4):
                    for v in range(4):
                        z, states, _, _, _ = ar.run(u, v)
                        if v == 0:
                            mid.append(states[1])
                        scores.append(z)
                table = [sum(diff(z, x) for x in scores) for z in scores]
                rows.append(
                    dict(
                        idx=[t, b, i, j, flip, bare, off],
                        init=states[0],
                        mid=mid,
                        score=table,
                        calls=ar.meter,
                    )
                )
    print(t, b, flip, bare, len(rows), flush=True)
    return rows


def build(folder):
    assert seal41() == read(HOME41 / "seal.json")
    jobs = [
        (t, b, m, r)
        for t in SIZES41
        for b in range(2)
        for m in range(1 if t == "bbob" else 2)
        for r in range(2)
    ]
    with ProcessPoolExecutor(max_workers=min(os.cpu_count() or 2, 10)) as pool:
        fs = [pool.submit(measure, *spec) for spec in jobs]
        rows = [r for f in fs for r in f.result()]
    assert len(rows) == 2336
    old = grid(folder)
    ref = {tuple(r["idx"]): r for r in old}
    for row in rows:
        t, b, i, j, m, r, o = row["idx"]
        if not m and not r:
            before = ref[t, b, o, i, j]
            assert before["init"] == row["init"][: len(FIELD)]
            assert row["score"] == sum(before["table"], [])
    put(folder / "contexts.json", rows)
    put(
        REV / "meter.json",
        dict(n=len(rows), calls=sum(r["calls"] for r in rows), sha=digest(rows)),
    )


if __name__ == "__main__":
    build(Path(sys.argv[1]))
