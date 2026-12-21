"""Escalate representation and evidence failures with exact witnesses, not the previous code."""

from .study import *


def developments():
    drafts = read(ROOT32 / "code.json")
    histories32 = histories()
    changes = {}
    for k, r in read(ROOT32 / "rounds.json").items():
        q = r["result"]
        if q.get("retained_order") == len(histories32) and q["altered"]:
            f = decode(drafts[k]["text"], "change")
            changes[k] = [transform(f, z) for z in histories32]
    return histories32, changes


def assess(role, f, zs, changes):
    if role == "claim":
        return probes(f)
    if role == "counter":
        r = Counter()
        for a, b, x, y, c, d in product((0, 1, 3), repeat=6):
            if c * d == 0:
                continue
            e = [a, b, x, y, c, d]
            v = transform(f, e)
            if v[4] <= 0 or v[5] <= 0:
                raise ValueError("cost must be positive")
            for i in range(6):
                r[str(i)] += int(v[i] != e[i])
            r["candidate_equal"] += int(v[:2] == e[:2])
            r["cost_equal"] += int(v[4:] == e[4:])
        return dict(r)
    data = []
    drift = Counter()
    mismatch = 0
    first = None
    for j, z in enumerate(zs):
        a = transform(f, z)
        mismatch += int(order(a) != order(z))
        data.append(tuple(a))
        for k, sets in changes.items():
            b = transform(f, sets[j])
            if a != b:
                drift[k] += 1
                if not first:
                    first = [z[-4:], sets[j][-4:], a[-4:], b[-4:]]
    return dict(classes=len(set(data)), breaks=mismatch, drift=drift, witness=first)


def rebuild(live=False):
    advice = read(ROOT32 / "advice.json")
    book = {} if live else read(ROOT32 / "revise.json")
    zs, changes = developments()
    record = {}
    for i in range(5):
        for idx, role in enumerate(["basis", "counter", "claim"]):
            if role == "basis":
                goal = "def basis(z): z is an ordered list of 15 signed integers. Represent the same evidence by 15 new integers in corresponding positions. Return the list. Need identical output across equivalent measurement units and origins. Preserve distinctions and ties."
            elif role == "counter":
                goal = "def counter(z): a six-integer receipt [old result, new result, old rival score, new rival score, old calls, new calls]. Invent a stress test for fake gains. Return a modified receipt of length six with positive costs that should lead to the SAME verdict about the actual policies. Use no other inputs."
            else:
                goal = "def claim(a,b,r,s,c,d): old and new outcomes are a,b. The rival observations r,s were chosen by each policy. c,d are the old and new resource expenditures, an unrelated unit. Larger scores are better. Return a bool, True only if the change is genuine progress. Invent a minimal rule. Previous programs missed all 54 strict wins at equal cost. Example: a=-1,b=0,r=-1,s=-1,c=d=1 was rejected."
            recent = [v for k, v in record.items() if k.startswith(role)]
            context = str(recent[-1:])[-400:]
            if i >= 2 and role == "basis":
                context += " You can use sorted(), set(), list.index(), list comprehensions and comparisons. No imports."
            prompt = (
                "Write only Python "
                + goal
                + " No imports, floats, division, randomness, lambda or keyword arguments. Up to 8 lines. "
                + advice["critic" + str(idx)]["answer"]
                + " Recent test results "
                + context
            )
            k = role + ("fix" if role == "claim" else "") + str(i)
            txt = request(
                LIVE if live else None,
                book,
                k,
                prompt,
                73911 + i * 3 + idx,
                235,
                0.15 + 0.14 * i,
            )
            try:
                result = assess(role, decode(txt, role), zs, changes)
            except Exception as e:
                result = dict(error=type(e).__name__ + " " + str(e)[:50])
            record[k] = result
            print(k, result, flush=True)
    put(ROOT32 / "revise.json", book)
    put(ROOT32 / "responses.json", record)


if __name__ == "__main__":
    rebuild(len(sys.argv) > 1)
