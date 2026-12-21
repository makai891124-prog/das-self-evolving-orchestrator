"""Change admission separately from verification. Keep the previous comparator visible."""

import ast
from .induce import *
from .abstract import states, envelope


def guards():
    observed = {}
    for key, z in {
        **read(HERE / "generations.json"),
        **read(HERE / "review.json"),
    }.items():
        if not key.startswith(("actor", "change")):
            continue
        try:
            f = parse(z["text"], "use")
        except (ValueError, SyntaxError):
            continue
        for node in ast.walk(f):
            if (
                isinstance(node, ast.If)
                and len(node.body) == 1
                and isinstance(node.body[0], ast.Return)
            ):
                if ast.unparse(node.body[0].value) == "-1":
                    observed.setdefault(ast.unparse(node.test), key)
    return observed


def revise(data):
    old = programs()[0][1]
    original = parse(old, "use")
    test = monitor(read(HERE / "monitor.json"))
    opportunities = guards()
    report = []
    for stage, g in enumerate(data):
        runs = forks(g)
        details = []
        for route in runs:
            main = e.balance(e.act(route, old, 0))
            zero = e.balance(e.act(route, old, 0, blank=True))
            details.append((main, zero))
        summary = []
        for expr, name in opportunities.items():
            f = parse(old, "use")
            f.body.insert(0, ast.parse("if " + expr + ": return -1").body[0])
            s = ast.unparse(f)
            net = work = active = early = lead = vs_blank = changed = 0
            for route, (m, b) in zip(runs, details):
                p = e.balance(e.act(route, s, 0))
                q = e.balance(e.act(route, s, 0, blank=True))
                net += m["loss"] - p["loss"]
                work += p["cycles"] - m["cycles"]
                vs_blank += q["loss"] - b["loss"]
                active += int(any(p["actions"]))
                changed += int(p["actions"] != m["actions"])
                for row in states(route, s, 0):
                    if row[5] < len(route) and all(test(envelope(s, 0, row))):
                        early += 1
                        lead += len(route) - row[5]
                        break
            summary.append([net, work, active, early, lead, vs_blank, changed])
        report.append(summary)
    viable = []
    for i, expr in enumerate(opportunities):
        gains, costs, activity, early, lead, blank, moved = zip(*(r[i] for r in report))
        if (
            min(activity) > 0
            and min(gains) >= 0
            and max(costs) <= 0
            and max(blank) <= 0
            and sum(early)
        ):
            viable.append(
                [min(gains), sum(gains), sum(early), sum(lead), -sum(costs), i]
            )
    if not viable:
        raise ValueError("no eligible change")
    pick = max(viable)[-1]
    condition = list(opportunities)[pick]
    original.body.insert(0, ast.parse("if " + condition + ": return -1").body[0])
    return dict(
        guards=list(opportunities.items()),
        history=report,
        eligible=viable,
        index=pick,
        condition=condition,
        source=ast.unparse(original),
    )


def bundle():
    z = read(HERE / "inferred.json")
    return (
        check_relation(z["relation"]),
        z["splices"],
        monitor(read(HERE / "monitor.json")),
    )


def groups_for(route, programs_, relation, pool, model):
    return [audit(route, s, k, relation, pool, model) for s, k, _ in programs_]


def totals(rows):
    return dict(
        n=len(rows),
        joint=sum(bool(r["joint"]) for r in rows),
        legacy=sum(bool(r["legacy"]) for r in rows),
        lead=sum(48 - r["joint"] for r in rows if r["joint"]),
        partial=[sum(bool(r["partial"][j]) for r in rows) for j in range(3)],
        quiet=[sum(r["quiet"][j] for r in rows) for j in range(3)],
        later=[sum(r["subsequent_movement"][j] for r in rows) for j in range(3)],
        unknown=[sum(r["undetermined_quiet"][j] for r in rows) for j in range(3)],
    )


def recover(data):
    relation, pools, test = bundle()
    prior, designs = programs()
    rtn = []
    for s, group in enumerate(data):
        rows = []
        primary = []
        for i, route in enumerate(streams(group)):
            job, wd = (14, False) if i < 6 else (23, True)
            w = pools[str((job, wd, False))]
            block = groups_for(route, designs, relation, w, test)
            rows.extend(block)
            primary.append(audit(route, *prior[1:3], relation, w, test))
        rtn.append(dict(all=totals(rows), primary=totals(primary)))
    u, j = divmod(336, len(designs))
    case = audit(
        streams(data[-1])[u],
        *designs[j][:2],
        relation,
        pools[str((23, True, False))],
        test,
        True
    )
    return dict(case=case, dev=rtn)


if __name__ == "__main__":
    data = history(Path(sys.argv[1]))
    z = recover(data)
    put(HERE / "history.json", z)
    print(z["dev"][-1], flush=True)
    z = revise(data)
    print(z["condition"], z["eligible"])
    put(HERE / "surgery.json", z)
