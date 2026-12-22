"""Final retrospective check, including identical history / different tape conflicts."""

from .guard import *


def prior(tag):
    index = {tuple(x["idx"]): x for x in read(HOME41 / "losses.json")}
    rows = []
    for b, off in product([0, 1], [False, True]):
        for idx, tape, obs in old_cases(tag, b, off):
            if idx not in index:
                continue
            old = index[idx]
            reference = view(extend(tape.row, tape.start, "near", tape.seed)[0])
            results = []
            for q, table in enumerate([old["result"]] + old["tapes"]):
                data = Tape(tape.row, tape.start, tape.seed + q * 30000000)
                control = Controller(data)
                path, decisions = control.solve("selected")
                commit = decisions[0][0]
                y = view(path)
                results.append(
                    dict(
                        immediate=table[commit],
                        first=commit,
                        choice=diff(y, reference),
                        switches=sum(
                            ka[0] != kb[0] for ka, kb in zip(decisions, decisions[1:])
                        ),
                        score=float(f"{y:.8g}"),
                    )
                )
            rows.append(dict(idx=idx, group=old["upper"], probes=results))
    return rows


if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=5) as pool:
        rows = [r for part in pool.map(prior, AREAS) for r in part]
    stats = Counter((r["group"], r["probes"][0]["choice"]) for r in rows)
    print(stats)
    assert len(rows) == 352
    put(HOME41 / "resolution.json", rows)
