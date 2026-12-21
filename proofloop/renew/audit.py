"""Check provenance, distinguish loss of a guarantee from an observed reversal."""

from .boxes import *
from .schedule import index, hit, predict, encode
from ..reach_context import issued
from itertools import product
from dataclasses import dataclass


@dataclass
class Ticket:
    # This is an in-memory receipt within a single pinned replay process.
    # The ambient environment must be supplied by the trusted event source.
    context: tuple
    reference: str
    k: int
    violated: bool = False
    retired: bool = False

    def record(self, residual):
        self.violated |= any(residual)

    def check(self, context, key, p, book, *, compiled=None, tree=1):
        if (context, key[1], key[2]) != (self.context, self.reference, self.k):
            self.retired = True
        if self.retired:
            return "different"
        if self.violated:
            return "refuted"
        if len(p) != 9 or any(
            type(v) != int or not 0 <= v <= n for v, n in zip(p, MAX)
        ):
            return "unknown"
        if compiled is not None:
            if hit(compiled, key, p):
                return "reuse"
            if not predict(tree, encode(key, p)):
                return "deferred"
        elif match(book, key, p):
            return "reuse"
        return "rechecked" if exact(key, p) else "unknown"


def studied(book, scheduler, cases, extra):
    compiled = index(book)
    tree = read(HERE / "schedule.json")["tree"]
    counts = Counter()
    nonscheduled = Counter()
    heldout = Counter()
    program = Counter()
    sample = {}
    for n, key, p, tail in cases:
        # Frozen challenger includes masks never requested in development.
        for mask in range(256):
            q = edit(p, mask)
            usable = hit(compiled, key, q)
            if usable != match(book, key, q):
                raise ValueError("index")
            ok = exact(key, q)
            same = q == p
            if usable and not ok:
                raise ValueError("cached proof discrepancy")
            if same and not ok:
                raise ValueError("unproved unchanged point")
            for target in [counts] + ([heldout] if mask not in extra else []):
                target["n"] += 1
                target["same"] += same
                target["reuse"] += usable
                target["certified"] += ok
                target["changed_inputs"] += not same
                target["saved_on_changed"] += usable and not same
            if scheduler:
                try:
                    z = prediction(scheduler, q, key[2])
                except Exception:
                    z = 1
                program["requested"] += z
                program["unnecessary"] += z and not ok
                program["miss"] += not z and ok
                if not usable:
                    program["fallback"] += z
                    program["miss_after_cache"] += not z and ok
            # Monitor full suffixes of two precommitted probes per historical decision.
            if mask not in (255, (n * 119 + 61) % 255):
                continue
            stats = nonscheduled
            stats["trials"] += 1
            context = (n // len(DESIGNS),)
            receipt = Ticket(context, key[1], key[2])
            online = Ticket(context, key[1], key[2])
            issued_at = None
            renewed = None
            first = None
            search = None
            for i, row in enumerate(tail):
                if issued_at is None:
                    status = receipt.check(context, key, q, book)
                    if status in ("rechecked", "reuse"):
                        issued_at = i
                        stats["late_same" if i else "immediate"] += 1
                if renewed is None and first is not None and exact(key, q):
                    renewed = i
                    stats["new_value"] += 1
                if search is None:
                    decision = online.check(
                        context, key, q, book, compiled=compiled, tree=tree
                    )
                    stats["scheduled_calls"] += decision in ("unknown", "rechecked")
                    stats["online_" + decision] += 1
                    if decision in ("reuse", "rechecked"):
                        search = i
                    stats["visits"] += 1
                q, diff, _ = step(key, q, row)
                receipt.record(diff)
                online.record(diff)
                if online.violated:
                    # Mint a distinct receipt against the newly paid balance only.
                    online = Ticket(context, key[1], key[2])
                if issued_at != None or renewed != None or search != None:
                    stats["post"] += 1
                    if any(diff):
                        raise ValueError("revalidation refuted")
                if receipt.violated and first is None:
                    first = i + 1
                    stats["refuted"] += 1
                    if mask == 255:
                        stats["cold_refuted"] += 1
                    # A restored controller snapshot must never revive a refuted ledger.
                    if receipt.check(context, key, p, book) != "refuted":
                        raise ValueError("ABA")
                    sample.setdefault("refuted", [n, mask, first, list(diff)])
            oracle = issued_at if issued_at != None else renewed
            stats["eager_calls"] += len(tail) if oracle == None else oracle + 1
            if search != oracle:
                if oracle == None or search != None and search < oracle:
                    raise ValueError("early")
                stats["delayed"] += 1
                stats["lost_lead"] += (len(tail) if search == None else search) - oracle
            if first == None and issued_at == None:
                stats["unresolved"] += 1
    return dict(
        cube=counts,
        unseen_masks=heldout,
        program=program,
        suffix=nonscheduled,
        sample=sample,
    )


def factorial(route, job, off, cap):
    old = PRIOR[1]
    choices = (old, MUTANT)
    context = (job, off, cap)
    mapping = MAP[str((job, off))]
    cells = []
    for a, b in product(choices, repeat=2):
        result = issued(a, b, route, mapping, TEST)
        if off and result["tools"] or not cap and result["calls"] != 2304:
            raise ValueError("budget")
        cells.append(result)
    rows = [list(states(route, s, 0)) for s in choices]
    paid = sum(a[0] != b[0] for a, b in zip(*rows))
    masked = sum(a[1] != b[1] for a, b in zip(*rows))
    # Contrast order OO, ON, NO, NN. A cell's information score is shadow minus live loss.
    oo, on, no, nn = [v["totals"][1] for v in cells]
    if oo + nn != on + no or no - oo != cells[0]["loss"] - cells[2]["loss"]:
        raise ValueError("drift")
    d = Ticket(context, old, 0)
    if d.check(context, (MUTANT, MUTANT, 0), snapshot(rows[1][0]), {}) != "different":
        raise ValueError("reference")
    # Evaluate suffix of changed actor with original comparator from the same origin.
    t = cells[3]["joint"]
    later = (
        sum(abs(v[-1].loss - u[-3].loss) for u, v in zip(rows[1][t:], rows[0][t:]))
        if t != None
        else None
    )
    return dict(
        cells=cells,
        paid=paid,
        masked=masked,
        real=no - oo,
        reference=on - oo,
        diagonal=nn - oo,
        later=later,
    )


def contrast(rows):
    n = sum(r["cells"][3]["joint"] != None for r in rows)
    return dict(
        n=len(rows),
        paid=sum(r["paid"] for r in rows),
        masked=sum(r["masked"] for r in rows),
        moved=n,
        original=sum(r["cells"][0]["joint"] != None for r in rows),
        fixed=sum(r["cells"][2]["joint"] != None for r in rows),
        lost=sum(
            r["cells"][3]["joint"] != None
            and (
                r["cells"][2]["joint"] == None
                or r["cells"][2]["joint"] > r["cells"][3]["joint"]
            )
            for r in rows
        ),
        witnessed=sum(bool(r["later"]) for r in rows),
        gain=sum(r["real"] for r in rows),
        shift=sum(r["reference"] for r in rows),
        apparent=sum(r["diagonal"] for r in rows),
    )


def identify():
    # Infer a minimal linear contrast on the four cells. Unit interventions
    # are on physical streams, not scores. The desired orientation is lower live loss.
    # Inputs: old live, new live, old shadow, new shadow.
    def response(x):
        return [x[j] - x[i] for i, j in product((0, 1), (2, 3))]

    design = [response([int(i == j) for j in range(4)]) for i in range(4)]
    targets = {"actor": [1, -1, 0, 0], "reference": [0, 0, -1, 1]}
    plans = {}
    for label, y in targets.items():
        candidates = [
            w
            for w in product((-1, 0, 1), repeat=4)
            if [sum(i * j for i, j in zip(w, r)) for r in design] == y
        ]
        plans[label] = list(
            min(
                candidates,
                key=lambda w: (sum(map(abs, w)), sum(abs(w[i]) for i in (1, 2, 3)), w),
            )
        )
    return dict(design=design, plans=plans)


def check_design(rows):
    expr = identify()
    for r in rows:
        s = [v["totals"][1] for v in r["cells"]]
        for name, column in [("actor", "real"), ("reference", "reference")]:
            if sum(i * j for i, j in zip(s, expr["plans"][name])) != r[column]:
                raise ValueError("contrast")
    return expr


def archaeology(cache):
    model = read(HERE / "model.json")
    book = loadbook(model["book"])
    receipts = {}
    for tag, g, dates in histories(cache):
        rows = [factorial(r, 23, True, False) for r in e.routes(e.bank(g, 23, True))]
        result = studied(
            book, model["scheduler"], examples(streams(g), dates), model["tests"]
        )
        receipts[tag] = dict(
            trials=result, old=contrast(rows), proof=check_design(rows)
        )
        print(tag, result["suffix"], receipts[tag]["old"], flush=True)
    put(HERE / "audit.json", receipts)


if __name__ == "__main__":
    import sys

    archaeology(Path(sys.argv[1]))
