"""Proof read sets. This module is outside the first lock. No model callbacks."""

from .renew.blind import *
from .reach.abstract import outputs, Unsupported
import ast
from time import process_time_ns, perf_counter_ns
from statistics import median
from operator import itemgetter

NEXT = {
    "continuation": (
        "DAAG",
        22415287,
        {
            "codling": 99,
            "cuckoos": 120,
            "dewpoint": 72,
            "frogs": 212,
            "hills2000": 56,
            "intersalt": 52,
        },
    )
}


class Observed(dict):
    def __getitem__(self, name):
        i, v = super().__getitem__(name)
        if i != None:
            self.record(i)
        return v


def derive(key, p):
    # Capture dependencies of the proof computation, including failed attempts.
    # State-derived entries in an interval environment remember their source.
    reads = {}

    def take(i):
        reads[i] = p[i]
        return p[i]

    def branch(src, side):
        k = key[2]
        if take(6 + side):
            return True
        t = take(4 + side)
        if not t and k:
            return False

        def emit(later):
            try:
                node = e.compile_rule(src)
                if len(list(ast.walk(node))) > 240:
                    return None
                v = [
                    (None, (0, 0)) if side else (i, (p[i], LIMIT if later else p[i]))
                    for i in range(4)
                ]
                v += [
                    (None, (t + 1, LIMIT) if later else (t, t)),
                    (8, (p[8], LIMIT if later else min(LIMIT, p[8] + 1))),
                    (None, (k, k)),
                ]
                env = Observed(zip((z.arg for z in node.args.args), v, strict=True))
                env.record = take
                return tuple(sorted(outputs(node.body, env)))
            except (ValueError, Unsupported, SyntaxError, KeyError):
                return None

        first = emit(False) if t else (-1,)
        if first == None or any(x > 0 for x in first):
            return False
        if (t and first == (-1,)) or t == LIMIT:
            return True
        later = emit(True)
        return later != None and not any(x > 0 for x in later)

    answer = branch(key[0], 0) and branch(key[1], 1)
    return bool(answer), tuple(reads)


# The store lives within one verifier version. Cache unknown as unknown;
# never treat a miss, or a failed proof, as a proof of movement.
class Store:
    def __init__(self, mode, table, tree):
        self.mode = mode
        self.table = table
        self.tree = tree
        self.memory = {}
        self.stats = Counter()

    def ask(self, key, p):
        if self.mode in ("guards", "combined", "tree") and hit(self.table, key, p):
            self.stats["guard"] += 1
            return True
        if self.mode == "tree" and not predict(self.tree, encode(key, p)):
            self.stats["defer"] += 1
            return False
        if self.mode in ("eager", "guards", "tree"):
            self.stats["probes"] += 1
            return exact(key, p)
        buckets = self.memory.setdefault(key, {})
        for get, b in buckets.values():
            y = b.get(get(p))
            if y != None:
                self.stats["reuse_yes" if y else "reuse_unknown"] += 1
                return y
        self.stats["probes"] += 1
        if self.mode == "full":
            answer, ids = exact(key, p), tuple(range(9))
        else:
            answer, ids = derive(key, p)
        if ids not in buckets:
            buckets[ids] = (itemgetter(*ids), {})
        get, b = buckets[ids]
        b[get(p)] = answer
        self.stats["reads"] += len(ids)
        return answer


def points(g, h):
    for cap in (False, True):
        for job, off in product((14, 23), (False, True)):
            routes = list(e.routes(e.bank(h if off else g, job, off, cap)))
            for n, key, p, tail in examples(routes):
                partial = tuple(v // 2 if i < 6 else v for i, v in enumerate(p))
                changed = (MUTANT, key[1], key[2])
                for label, k, q in [
                    ("actor", changed, p),
                    ("partial", key, partial),
                    ("cold", key, edit(p, 255)),
                    ("edit", key, edit(p, (n * 119 + 61) % 255)),
                ]:
                    yield label, k, q, tail


def observations(data):
    seq = []
    for label, key, p, tail in data:
        for i, event in enumerate(tail):
            seq.append((key, p, label, i))
            if exact(key, p):
                break
            p, _, _ = step(key, p, event)
    return seq


def measure(seq, mode, table, tree):
    store = Store(mode, table, tree)
    answers = []
    for key, p, label, i in seq:
        answers.append(store.ask(key, p))
    return answers, store.stats


def compare(groups, table, tree):
    seq = observations(points(*groups))
    truth = [exact(k, p) for k, p, _, _ in seq]
    scores = {}
    for mode in ("eager", "tree", "full", "guards", "trace", "combined"):
        answers, stats = measure(seq, mode, table, tree)
        stats["opportunities"] = sum(truth)
        stats["n"] = len(seq)
        for y, z, (_, _, s, i) in zip(answers, truth, seq):
            if y and not z:
                raise ValueError("unjustified")
            if z and not y:
                stats["missing"] += 1
                stats["miss_" + s] += 1
                if i == 0:
                    stats["first_" + s] += 1
        scores[mode] = dict(stats)
    # Independent end-to-end check on the exact schedules. No further edits mid-path.
    suffix = 0
    for label, key, p, tail in points(*groups):
        stable = False
        for event in tail:
            if not stable:
                stable = exact(key, p)
            p, diff, _ = step(key, p, event)
            if stable:
                suffix += 1
                if any(diff):
                    raise ValueError("bad tail")
    return dict(scores=scores, paid_after=suffix)


def recover(cache, tag):
    d = read(HERE / (tag + ".json"))
    banks = [{}, {}]
    for k, source in d["sources"].items():
        rows = read(cache / (k + ".json"))["rows"]
        local = [[a, b, {t: r[t] for t in e.LOCAL}] for a, b, r in rows]
        for g, part, z in zip(banks, (rows, local), ("trace", "isolated")):
            if e.hash_of(part) != source[z]:
                raise ValueError("changed history")
            g[k] = dict(rows=part, telemetry=d["telemetry"][k])
    return banks


def setup():
    return (
        index(loadbook(read(HERE / "model.json")["book"])),
        read(HERE / "schedule.json")["tree"],
    )


def revise(cache):
    table, tree = setup()
    runs = {}
    rounds = []
    for tag in PANELS:
        report = compare(recover(cache, tag), table, tree)
        runs[tag] = report
        costs = {}
        for mode in report["scores"]:
            total = sum((Counter(q["scores"][mode]) for q in runs.values()), Counter())
            costs[mode] = [total["missing"], total["probes"], total["reads"]]
        best = min(costs, key=costs.get)
        rounds.append(dict(costs=costs, best=best))
        print(tag, best, costs, flush=True)
    put(HERE / "revision.json", dict(training=runs, rounds=rounds, decision=best))


def lock():
    if freeze() != read(HERE / "lock.json"):
        raise ValueError("first seal")
    files = [HERE / (t + ".json") for t in [*PANELS, "revision", "lock"]] + [
        Path(__file__)
    ]
    return {
        p.name: sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        for p in files
    }


def confirm(cache):
    if lock() != read(HERE / "second.json"):
        raise ValueError("second seal")
    target = HERE / "continuation.json"
    with patch.dict(PANELS, NEXT):
        groups, timing, sources = acquire(
            "continuation", cache, read(target) if target.exists() else {}
        )
    table, tree = setup()
    reference = read(HERE / "revision.json")["decision"]
    result = compare(groups, table, tree)
    trials = {}
    for cap in (True, False):
        for off in (False, True):
            paths = list(e.routes(e.bank(groups[int(off)], 23, off, cap)))
            cells = [factorial(r, 23, off, cap) for r in paths]
            check_design(cells)
            trials[str((cap, off))] = contrast(cells)
    put(
        target,
        dict(
            sources=sources,
            telemetry=timing,
            decision=reference,
            comparison=result,
            contrasts=trials,
        ),
    )
    print(reference, result, flush=True)


def benchmark(cache):
    # Diagnostic process CPU timings. Include creation of the per-stream store.
    # Both the static cache index and input traces are prepared before timing.
    table, tree = setup()
    seq = observations(points(*recover(cache, "continuation")))
    expected = [exact(k, p) for k, p, _, _ in seq]
    modes = ["eager", "tree", "full", "guards", "trace", "combined"]
    for cold in (True, False):
        result = {m: [] for m in modes}
        elapsed = {m: [] for m in modes}
        for i in range(12):
            for mode in modes[i % 6 :] + modes[: i % 6]:
                if cold:
                    for f in (prove, scope, possible):
                        f.cache_clear()
                else:
                    measure(seq, mode, table, tree)
                start = process_time_ns()
                wall = perf_counter_ns()
                answers, _ = measure(seq, mode, table, tree)
                elapsed[mode].append(perf_counter_ns() - wall)
                result[mode].append(process_time_ns() - start)
                if mode != "tree" and expected != answers:
                    raise ValueError("disagreement")
        print(
            "cleared" if cold else "warm",
            len(seq),
            {k: round(median(v) / 1e6, 3) for k, v in result.items()},
            {k: round(median(v) / 1e6, 3) for k, v in elapsed.items()},
            flush=True,
        )


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        put(HERE / "second.json", lock())
    else:
        dict(revise=revise, confirm=confirm, benchmark=benchmark)[sys.argv[1]](
            Path(sys.argv[2])
        )
