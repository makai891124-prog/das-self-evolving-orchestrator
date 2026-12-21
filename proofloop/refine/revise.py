"""Repair the discovered support gap. Offline selection retains all incomparable tradeoffs."""

from .engine import *
from unittest.mock import patch
from . import engine
from ..renew_paths import PANELS


def refit(cache):
    spec = read(HERE / "learned.json")["rules"]
    trace = []
    for tag in [*PANELS, "continuation"]:
        temporary = verify(spec)
        part.cache_clear()
        with patch.object(engine, "revised", return_value=temporary):
            failures = Counter()
            delayed = 0
            for label, key, p, tail in checked(recover(cache, tag)):
                for event in tail:
                    if intrinsic("Y", key, p):
                        break
                    if exact(key, p):
                        delayed += 1
                        for h, s in enumerate(key[:2]):
                            v = (p[:4] if not h else (0,) * 4) + (
                                p[4 + h],
                                p[8],
                                key[2],
                            )
                            if not p[6 + h] and not part("Y", s, h, v):
                                failures[SOURCES.index(s), h] += 1
                        break
                    p = step(key, p, event)[0]
        round_ = dict(
            panel=tag,
            late=delayed,
            failures=[[list(k), v] for k, v in failures.items()],
            changes=[],
        )
        for i, h in failures:
            s = SOURCES[i]
            proposal = prove_pool(s, h, natural(s))[0]
            old = spec[i][h]
            merged = list(dict.fromkeys(old + proposal))
            if merged != old and obligation(s, h, merged) == None:
                spec[i][h] = merged
                round_["changes"].append([i, h, proposal])
        trace.append(round_)
        print(round_, flush=True)
    part.cache_clear()
    put(HERE / "refit.json", dict(history=trace, rules=spec))


def tune(cache):
    refit(cache)
    revised()
    modes = ["walk", "+", "tree", "X", "X+", "Y", "Y+"]
    panels = {}
    for tag in [*PANELS, "continuation"]:
        items = checked(recover(cache, tag))
        score = review(sample(items), modes)
        logs = measure_live(items, modes, 3)
        z = choose(logs, score)
        panels[tag] = dict(results=score, costs=logs, choice=z)
        print(tag, score["Y"], z["winners"], flush=True)
    total = {
        m: sum((r["results"][m] for r in panels.values()), Counter()) for m in modes
    }
    observations = {
        m: [z for r in panels.values() for z in r["costs"][m]] for m in modes
    }
    plan = choose(observations, total)
    print(plan, flush=True)
    put(HERE / "prices.json", dict(modes=modes, panels=panels, plan=plan))


if __name__ == "__main__":
    tune(Path(sys.argv[1]))
