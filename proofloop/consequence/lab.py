"""Elicit experiments and second-cohort decision programs. Evaluate with measured history."""

from .history import *
from ..eligibility.propose import SYSTEM
from ..summit.program import parse, run
from hashlib import sha256
import json
from functools import lru_cache


@lru_cache(None)
def code(s, k):
    return parse(s, k)


def after(src, x, y, k, u, v):
    if src == "hold":
        return k
    ans = run(code(src, "adjust"), x, y, k, u, v)
    if type(ans) != int or not 0 <= ans <= 6:
        raise ValueError("allocation outside [0,6]")
    return ans


def trials(src, g, u, v):
    values = run(code(src, "trial"), g, u, v)
    if (
        type(values) != list
        or len(values) > 8
        or not all(type(k) == int and 0 <= k <= 6 for k in values)
    ):
        raise ValueError("return a list of up to 8 integer splits between 0 and 6")
    return sorted(set(values))


def examples():
    out = []
    records = read(HERE / "effects.json")
    for t in ("mistake", "missed", "saved", "right"):
        r = [d for d in records if d["category"] == t]
        out.append(
            [t, len(r)]
            + [
                sum(z[k] for z in r)
                for k in ("gain", "recovery_queries", "next_forfeited")
            ]
        )
    return out


def price(records):
    return {k: max(1, v // 10000) for k, v in calibration(records).items()}


def probe_screen(src):
    ls = []
    for i in (6, 12, 18):
        for x in ([15, -4, 7, 6, -1, 0], [-21, 5, -2, 11, -7, 0], [0] * 6):
            for a, b in ((7, 31), (31, 7), (10, 10)):
                ls.append(tuple(trials(src, x * (i // 6), a, b)))
    return dict(splits=sorted(set(sum(ls, ()))), patterns=len(set(ls)))


def adjust_screen(src, examples):
    signals = []
    for a, b, k, u, v in examples:
        signals.append(after(src, a, b, k, u, v))
    return dict(
        switched=sum(s != r[2] for s, r in zip(signals, examples)),
        outputs=sorted(set(signals)),
    )


def real_probes(book):
    p = price(book)
    tasks = []
    for j, task in enumerate(jobs()):
        rows = list(book.values())[j % len(book)]["rows"]
        a, b = zip(*(resolve(rows[i], task, False) for i in EARLY))
        for k in range(7):
            x = [rows[i][2][m][1][k] for i, m in zip(EARLY, a)]
            y = [rows[i][2][m][1][6 - k] for i, m in zip(EARLY, b)]
            tasks.append(
                (x, y, k, sum(p[m] for m in a) // 32, sum(p[m] for m in b) // 32)
            )
    return tasks


def generate(folder, dest=None):
    if dest:
        from orchestrator.adapt_history import local_request

        dest.mkdir(parents=True, exist_ok=True)
    history = examples()
    tests = real_probes(load(folder))
    bank = {} if dest else read(HERE / "drafts.json")
    notes = {k: [] for k in ("trial", "adjust")}
    tasks = {
        "trial": "Write def trial(g,u,v): invent counterfactual experiments for allocating six calls between a proposed solver A and a rival B. g lists their historical gains by table, positive favors A. u,v are measured per-step CPU costs for A and B, same units. Output a list of 1 to 7 distinct integers k between 0 and 6, allocating k to A, remaining 6-k to B. Explore how to price errors, probe uncertainty or reject the current choice. Include informative counterfactuals.",
        "adjust": "Write def adjust(x,y,k,u,v): choose how many of six calls to allocate to A for a new cohort after a paid pilot. 32 pilot cases each gave k queries to A, 6-k to B. x,y are lists of their 32 nonnegative improvements relative to starting range in thousandths, larger better. A zero for an untried arm means unknown. u and v are positive per-query CPU costs. Output one integer from 0 to 6. Decide when to trust, reverse, or split. Infer value from feedback rather than fixed classification points. Avoid multiplying large integers.",
    }
    for i in range(7):
        for j, (k, prompt) in enumerate(tasks.items()):
            key = k + str(i)
            prev = notes[k]
            hint = ""
            if prev and i not in (3, 5):
                hint = (
                    " Previous test: "
                    + str(prev[-1][1])[:170]
                    + " Program: "
                    + prev[-1][0][:360]
                    + ". Repair errors or explore a different tradeoff."
                )
            msg = (
                "Historical groups [class,count,net A gain,recovery queries for local losses,later gains forfeited when those queries are diverted]: "
                + str(history)
                + ". A and B share 12 paid observations.\n"
                + prompt
                + hint
                + " Only the function. Use integer //, no imports, no ** or /."
            )
            args = (SYSTEM, msg, 191930 + 2 * i + j, 300, 0.13 + 0.103 * i)
            sig = sha256(json.dumps(args).encode()).hexdigest()
            if dest:
                path = dest / (key + ".json")
                text = local_request(path, *args).replace("\r", "")
                bank[key] = dict(sha=sig, text=text, utc=read(path)["utc"])
            if bank[key]["sha"] != sig:
                raise ValueError("prompt drift")
            text = bank[key]["text"]
            try:
                result = (
                    probe_screen(text) if k == "trial" else adjust_screen(text, tests)
                )
            except Exception as ex:
                result = {"error": type(ex).__name__ + " " + str(ex)[:80]}
            notes[k].append((text, result))
            if dest:
                print(key, result, flush=True)
    if dest:
        put(dest / "drafts.json", bank)
    return notes


if __name__ == "__main__":
    generate(Path(sys.argv[1]), Path(sys.argv[2]) if len(sys.argv) > 2 else None)
