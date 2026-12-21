"""Where the old targets and the newly available targets disagree.
Use raw arrival scores to check impossibility even at full resolution."""

from .horizons import *
from collections import Counter


def solve(tag, ctx, data, r):
    pts = sorted({tuple(sorted(z)) for v in ctx.values() for _, _, z in v[tag]})
    # Raw arrival scores are the most informative possible observation.
    raw = len({u for row in pts for disj in row for a, b in disj for u in b})
    if encodings(pts, r, max(1, raw)) is None:
        return dict(impossible=True)
    for n in range(1, max(1, raw) + 1):
        c = encodings(pts, r, n)
        if c is not None:
            return dict(size=n, code=c, count=validate(data, ctx, tag, c))
    raise ValueError("bound")


def scorecodes(data, ctx):
    def replay(G, F, i, v, c):
        A, B = c
        # Full enumeration over first actions. Use explicit leaf sets.
        for j in G[i] | {i}:
            blocks = {}
            for k, value in enumerate(v):
                key = A.get(F[i][k], 0), B.get(F[j][k], 0)
                if key not in blocks:
                    blocks[key] = G[j] | {j}
                blocks[key] = {z for z in blocks[key] if F[z][k] >= value}
                if not blocks[key]:
                    break
            else:
                return j
        return None

    report = {}
    for name, G, F, T in data:
        new = ctx[name]["expanded"]
        earlier = defaultdict(list)
        for i, v, _ in ctx[name]["old"]:
            earlier[i].append(v)
        summaries = Counter()
        witness = None
        firsts = [list(front(F[j] for j in N | {h})) for h, N in enumerate(G)]
        for i, v, P in new:
            if covers(earlier[i], v):
                continue
            summaries["not_in_old"] += 1
            # Even all uncompressed arrival scores cannot attain it if the origin is lost.
            if any(
                all(
                    covers(
                        [tuple(q[k] for k in group) for q in firsts[j]],
                        tuple(v[k] for k in group),
                    )
                    for group in laws(F[j])
                )
                for j in G[i] | {i}
            ):
                raise ValueError("attainable without memory")
            if witness is None:
                raw = {s: s for row in F for s in row}
                if replay(G, F, i, v, [{}, raw]) is not None:
                    raise ValueError("old wins")
                j = replay(G, F, i, v, [raw, raw])
                if j is None:
                    raise ValueError("new fails")
                witness = dict(i=i, v=v, pivot=j, initial=F[i], arrival=F[j])
        for i, v, _ in ctx[name]["old"]:
            if not any(covers([q], v) for h, q, _ in new if h == i):
                raise ValueError("lost")
        report[name] = dict(new=summaries["not_in_old"], witness=witness)
    return report


def run(path):
    data = generate(path)
    ctx = {name: cases for name, cases, info in problems(data)}
    prior = json.loads((ROOT / "horizons.json").read_bytes())
    out = {}
    for tag in ["old", "expanded"]:
        values = {}
        for r in [1, 2, 3, 4, 5, 6, 7, 32]:
            row = solve(tag, ctx, data, r)
            print(tag, r, row.get("size"), flush=True)
            values[r] = row
            if str(r) in prior["models"][tag]:
                if row.get("size") != prior["models"][tag][str(r)].get("minimum"):
                    raise ValueError("regression")
        out[tag] = values
    out["growth"] = scorecodes(data, ctx)
    print(out["growth"], flush=True)
    put(ROOT / "capacity_delay.json", out)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
