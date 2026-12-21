"""Feedback, bounded program synthesis, ablations and held-out suffix scoring."""

import json, sys
from .events import *
from ..eligibility.propose import SYSTEM
from itertools import combinations
from collections import Counter
from hashlib import sha256


def request(folder, cache, key, prompt, seed, cap, temp):
    args = (SYSTEM, prompt, seed, cap, temp)
    h = sha256(json.dumps(args).encode()).hexdigest()
    if folder:
        from orchestrator.adapt_history import local_request

        path = folder / (key + ".json")
        src = local_request(path, *args).replace("\r", "")
        cache[key] = dict(sha=h, utc=read(path)["utc"], text=src)
    if cache[key]["sha"] != h:
        raise ValueError("changed prompt")
    return cache[key]["text"]


def summary(data):
    return dict(
        borrow=data["debt"],
        immediate_opportunity_switch=data["components"],
        six_transfer_offsets=data["rotations"]["(1, False)"][1],
        normalize_by_dose=data["rotations"]["(1, True)"][1],
        pilot_totals=[p["doses"][0] for p in data["pilots"]],
    )


def trials(src):
    rows = json.loads(src.strip().strip(chr(96)).removeprefix("json").strip())
    if not isinstance(rows, list) or not 1 <= len(rows) <= 12:
        raise ValueError("size")
    unique = []
    for r in rows:
        if len(r) != 2 or any(type(n) != int for n in r) or min(r) < 0 or max(r) > 6:
            raise ValueError("unpaired")
        if r[0] == r[1]:
            continue
        if r not in unique:
            unique.append(r)
    return unique


def search(history, s, trial):
    results = {}
    for k, l in trial:
        gains = []
        tail = []
        contrast = []
        ttl = []
        used = 0
        for routes_here in history:
            net = extra = other = 0
            for route in routes_here:
                main = balance(act(route, s, k))
                ctrl = balance(act(route, s, l))
                shadow = balance(act(route, s, k, blank=True))
                net += sum(main["g"])
                extra += sum(main["m"])
                other += sum(main["g"]) - sum(ctrl["g"])
                used += int(main["actions"] != shadow["actions"])
                ttl.append(main["stop"])
            gains.append(net)
            tail.append(extra)
            contrast.append(other)
        results[str([k, l])] = dict(
            net=gains,
            memory=tail,
            probe=contrast,
            changed=used,
            expiries=sorted(set(t for t in ttl if t != None)),
            censored=ttl.count(None),
        )
    return results


def streams(group):
    return [
        r for j, wd in [(14, False), (23, True)] for r in routes(bank(group, j, wd))
    ]


def discovery(groups, folder=None):
    cache = {} if folder else read(ROOT / "generation.json")
    seeds = summary(autopsy(groups))
    history = []
    archive = {}
    stages = []
    feedback = ""
    for stage, group in enumerate(groups):
        history.append(streams(group))
        prefix = (
            "Earlier resource experiment receipts (positive good) "
            + json.dumps(seeds)
            + ". "
            + feedback
        )
        pair_prompt = (
            prefix
            + " Design matched probes. Output ONLY a JSON array of pairs of DISTINCT integers 0 to 6. Each pair is two alternative initial query counts for A (B gets the rest of six). Choose up to four pairs for testing what creates delayed gains or harm, including unequal exposure. No words."
        )
        key = "stage" + str(stage)
        try:
            designs = trials(
                request(
                    folder,
                    cache,
                    key,
                    pair_prompt,
                    201072 + stage,
                    100,
                    0.38 + stage * 0.1,
                )
            )
        except (ValueError, TypeError):
            designs = []
        if folder:
            print(key, designs, flush=True)
        if designs:
            for i in range(4):
                question = (
                    prefix
                    + " Proposed paired pilots "
                    + str(designs)
                    + ". Write def use(x,y,a,b,t,d,k): ALL arguments are single integers. Cumulative paid progress x,y for A,B on distinct actions, actual call counts a,b. t past blocks, d number of domain changes, k original pilot allocation to A. Return ONE integer 0..6 queries for A now, B gets the remainder. Or return -1 to irreversibly retire this memory and always use B. Learn when to stop from evidence. Do not assume any fixed end time. Avoid multiplication overflow above a billion. "
                )
                question += [
                    "Test persistence after losses.",
                    "Try to refute stale transfer.",
                    "Detect when a pilot teaches nothing.",
                    "Find a different evidence-dependent forgetting rule.",
                ][i]
                code = key + "use" + str(i)
                s = request(
                    folder,
                    cache,
                    code,
                    question,
                    200098 + stage * 4 + i,
                    224,
                    0.14 + 0.17 * i,
                )
                try:
                    val = search(history, s, designs)
                    archive[code] = (s, designs)
                    if folder:
                        print(code, next(iter(val.values())), flush=True)
                except Exception as e:
                    if folder:
                        print(code, type(e).__name__, flush=True)
        scores = {k: search(history, *v) for k, v in archive.items()}
        ranked = []
        for label, tests in scores.items():
            for pair, r in tests.items():
                # Prefer worst collection, then total. Do not credit a constant policy with learning.
                if r["changed"]:
                    ranked.append(
                        (min(r["net"]), sum(r["net"]), sum(r["memory"]), label, pair)
                    )
        ranked.sort(reverse=True)
        best = ranked[0] if ranked else None
        if best:
            _, _, _, label, pair = best
            worst = ranked[-1]
            feedback = (
                " Last evaluated best "
                + str(scores[label][pair])
                + " from "
                + archive[label][0][:480]
                + " Worst "
                + str(scores[worst[-2]][worst[-1]])
                + ". net is gain vs B, memory gain vs erasure, probe vs alternative pilot, changed counts response to zeroing evidence. Improve bad domains without giving up real gains."
            )
        else:
            feedback = " No passing designs sensitive to paid evidence yet. Simpler short integer function, use comparisons and if statements."
        stages.append(dict(designs=designs, scores=scores, best=best))
        if folder:
            print("selected", best, flush=True)
    if folder:
        put(folder / "generation.json", cache)
    return dict(seed=seeds, stages=stages)


if __name__ == "__main__":
    folder = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    if folder:
        folder.mkdir(exist_ok=True, parents=True)
    groups = old(Path(sys.argv[1]))
    put((folder or ROOT) / "origins.json", autopsy(groups))
    put((folder or ROOT) / "fit.json", discovery(groups, folder))
