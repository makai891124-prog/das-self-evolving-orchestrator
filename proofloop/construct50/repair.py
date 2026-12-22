"""Ask for compact repairs after the initial failures. No objective in this filter."""

from .council import *


def retry(live):
    bank = {} if live else c.read(HERE / "retry.json")
    old = c.read(HERE / "programs.json")
    out = []
    rng = random.Random(5050)
    tests = []
    for _ in range(500):
        a = rng.randint(0, 1)
        tests.append(
            (
                (rng.randrange(8), rng.randrange(9), rng.randint(-4, 4)),
                (0 if a else rng.randrange(2), a, rng.randrange(2), rng.randrange(2)),
            )
        )
    sig = set()
    for i in range(-len(old["programs"]), 5):
        if i < 0:
            src = old["programs"][i]["src"]
        else:
            prompt = (
                "Five policies truncated or invalid. One required improvement AND deviation from the best simultaneously, impossible. Repair. Return ONLY two lines Python def bucket(r,p): followed by return and a SHORT signed integer expression, under 36 tokens. "
                "High priority coordinates will flip relative to the best vector. r[0]=disagreement in best 8, r[1] in worst 8, r[2]=signed empirical gain. "
                "p[0]=latest differs, p[1]=latest improved, p[2]=latest modified, p[3]=reserve differs. Use indices, + - * only. "
                "Prioritize "
                + [
                    "good vs bad contrast",
                    "novelty",
                    "uncertainty",
                    "gain vs reserve",
                    "interaction with the last change",
                ][i]
                + "."
            )
            src = c.v.request(
                LIVE if live else None,
                bank,
                "repair" + str(i),
                prompt,
                50590 + i,
                94,
                0.37 + i * 0.09,
            )
            src = "\n".join(
                l for l in src.splitlines() if not l.strip().startswith(chr(96) * 3)
            ).strip()
        try:
            seq = [c.execute(src, r, p) for r, p in tests]
            vals = sorted(set(seq))
            if len(vals) == 1:
                raise ValueError("flat")
            h = c.digest([vals.index(z) for z in seq])
            if h in sig:
                raise ValueError("duplicate")
            sig.add(h)
            item = dict(src=src, signature=h)
        except Exception as ex:
            item = dict(reject=type(ex).__name__)
        out.append(item)
        print("REPAIR50", i, item, flush=True)
    c.put(HERE / "retry.json", bank)
    c.put(HERE / "filters.json", dict(log=out, programs=[z for z in out if "src" in z]))


if __name__ == "__main__":
    retry(len(sys.argv) > 1)
