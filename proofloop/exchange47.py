"""v47 第 50 次响应的独立预注册检验，运行时只向标准输出写汇总。

唯一主检验使用原编码 main 起点设计 0 的两批。只在原门选择 q=1 的记录间，
按领域、批、设计、同先验组 i、末段法则分层。保留每层晚做人数，在所有位置
组合上均匀分配，包含终值持平者。以相对全读的直接净胜为统计量，对各层整数
计数多项式作卷积，给出包含并列的精确单侧尾概率。名义水准 0.05。其解释依赖
层内分配可交换。旧路由非随机，结果不能证明因果。其余分析均为反证或敏感性
检验，不用重复起点、镜像或撤工具臂扩充主样本量。

同层另枚举响应整包置换、只换历史、限制响应置换后晚做人数不变、再分旧位。
假想替换只改路由输入，保留原点、账本、计费和接收方终局。混合特征未必可达。
若替换从未影响得分，不能用随机化对照判定信息有用。逐项核对第 50 次付费点
是否与两种后续的自然首点重合。对照含遮蔽、旧时机、同一动作集的旧位、旧史
拟合和删除显式历史后的响应代理。后者的排名仍以旧历史为参考。

项目根目录运行 python -B -m proofloop.exchange47。只需要标准库与已生成回执。
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).parent / "query47"
TAGS = "bits bbob cuts iris regression wmodel star bicluster coverage packing communities maxflow".split()
ARMS = ("main", "cut", "bare")


def late(history, p):
    # Independent expansion of frozen local program zero, no imported evaluator.
    return int(p[9] + (p[0] < min(history)) + (p[1] > 0) + (p[2] > 0) + (p[3] > 0) > 2)


def proxy(p):
    # If the old buffer improved, a new record has no strictly better trial.
    # Verify rather than assuming this equivalence survives numerical ties.
    return int(p[9] + (p[3] == 0) + (p[1] > 0) + (p[2] > 0) + (p[3] > 0) > 2)


def duel(w, i, j):
    a = (w >> (30 * i + j)) & 1
    b = (w >> (30 * j + i)) & 1
    assert not a * b
    return a - b


def record(row, unit):
    x, r, ids = row["x"], row["r"], row["id"]
    assert bool(x) == (min(r) < 0)
    q = int(bool(x) and x[48] <= 24)
    assert ids["real"] // 3 == q
    if not q:
        return None
    p = row["obs"][1]
    w = int(row["win"], 16)
    assert len(x) == 93 and len(p) == 12 and x[0] == row["law"]
    assert all(duel(w, j, 0) == row["y"][j] for j in range(30))
    # With read or late the evidence point is the same first paid query.
    for now, old in ((3, 0), (5, 2)):
        assert row["hits"][now] == 1
        assert all(duel(w, now, j) == duel(w, old, j) for j in range(30))
    a = late(r, p)
    assert 3 + 2 * a == ids["real"]
    assert ids["blind"] == 3 and ids["prior"] == (4 if x[39] > 16 else 5)
    assert ids["imitate"] == (3 if x[22] > 0 else 5)
    assert ids["refit"] == (5 if x[45] > 2 else 3)
    assert late(r, [0] * 12) == 0
    alt = {
        k: ids[k]
        for k in (
            "blind",
            "prior",
            "imitate",
            "refit",
            "opposite",
            "withdraw",
            "first_only",
            "second_only",
        )
    }
    alt.update(
        old_binary=3 if x[39] > 16 else 5, late=5, only_response=3 + 2 * proxy(p)
    )
    for k, i in alt.items():
        if k in ids and k not in ("late",):
            assert row["delta"][k] == duel(w, ids["real"], i)
    return dict(
        stratum=(*unit, x[0]),
        old=int(x[39] > 16),
        r=r,
        p=p,
        a=a,
        d=duel(w, 5, 3),
        bit_mismatch=(p[0] < min(r)) != (p[3] == 0),
        alt=alt,
        w=w,
    )


def collect():
    data = defaultdict(list)
    for tag in TAGS:
        for batch in "01":
            raw = json.loads((ROOT / f"{tag}{batch}.json").read_text(encoding="utf8"))
            assert set(raw) == {
                f"{batch}_{o}_{m}"
                for o in "01"
                for m in ("0" if tag == "bbob" else "01")
            }
            for k, rows in raw.items():
                assert len(rows) == 16
                for z, row in enumerate(rows):
                    assert (row["i"], row["j"]) == divmod(z, 4)
                    for arm in ARMS:
                        data[arm, k[-1], k[2], batch].append(
                            record(row[arm], (tag, k, row["i"]))
                        )
    return data


def options(block, method):
    n = len(block)
    k = sum(z["a"] for z in block)
    assert 1 <= n <= 4
    if method == "quota":
        for chosen in combinations(range(n), k):
            yield tuple(int(i in chosen) for i in range(n))
    else:
        for perm in permutations(range(n)):
            if method == "history":
                actions = tuple(
                    late(block[j]["r"], z["p"]) for z, j in zip(block, perm)
                )
            else:
                actions = tuple(
                    late(z["r"], block[j]["p"]) for z, j in zip(block, perm)
                )
            if method != "response_quota" or sum(actions) == k:
                yield actions


def convolve(poly, counts):
    result = Counter()
    for s, n in poly.items():
        for t, m in counts.items():
            result[s + t] += n * m
    return result


def test(rows, method, split=False):
    blocks = defaultdict(list)
    for r in rows:
        blocks[r["stratum"] + ((r["old"],) if split else ())].append(r)
    obs = sum(r["a"] * r["d"] for r in rows)
    distribution = Counter({0: 1})
    mobile = variable = 0
    for block in blocks.values():
        freq = Counter()
        moved = set()
        for choices in options(block, method):
            freq[sum(a * z["d"] for a, z in zip(choices, block))] += 1
            moved.update(i for i, a in enumerate(choices) if a != block[i]["a"])
        if method == "quota":
            assert sum(freq.values()) == comb(len(block), sum(t["a"] for t in block))
        assert sum(z["a"] * z["d"] for z in block) in freq
        mobile += len(moved)
        variable += int(len(freq) > 1)
        distribution = convolve(distribution, freq)
    n = sum(distribution.values())
    mean = Fraction(sum(s * m for s, m in distribution.items()), n)
    tail = Fraction(sum(m for s, m in distribution.items() if s >= obs), n)
    assert obs in distribution
    return dict(
        strata=len(blocks),
        mobile_rows=mobile,
        variable_strata=variable,
        observed=obs,
        expected=str(mean),
        advantage=str(obs - mean),
        tail=str(tail),
        p=round(float(tail), 9),
        arrangements=n,
        support=[min(distribution), max(distribution)],
    )


def count(values):
    c = Counter(values)
    return [c[1], c[-1], c[0]]


def profile(data):
    rows = [r for r in data if r is not None]
    tests = {
        k: test(rows, k) for k in ("quota", "response", "response_quota", "history")
    }
    tests["within_old_bit"] = test(rows, "quota", True)
    controls = {}
    for k in rows[0]["alt"] if rows else []:
        controls[k] = dict(
            changed=sum(3 + 2 * r["a"] != r["alt"][k] for r in rows),
            direct=count(duel(r["w"], 3 + 2 * r["a"], r["alt"][k]) for r in rows),
            vs_read=count(duel(r["w"], r["alt"][k], 3) for r in rows),
        )
    actual = count(r["a"] * r["d"] for r in rows)
    if rows:
        assert actual == controls["blind"]["direct"]
    return dict(
        total=len(data),
        paid=len(rows),
        late=sum(r["a"] for r in rows),
        late_vs_read=count(r["d"] for r in rows),
        actual_vs_read=actual,
        proxy_bit_mismatch=sum(r["bit_mismatch"] for r in rows),
        controls=controls,
        tests=tests,
    )


def run():
    data = collect()
    panels = {}
    for arm in ARMS:
        for mode in "01":
            for design in "01":
                batches = [data[arm, mode, design, b] for b in "01"]
                assert all(len(x) == (192 if mode == "0" else 176) for x in batches)
                panels[f"{arm}_{mode}_{design}"] = dict(
                    combined=profile(batches[0] + batches[1]),
                    batches=[profile(x) for x in batches],
                )
    primary = panels["main_0_0"]["combined"]["tests"]["quota"]
    return dict(
        primary=primary,
        tail_at_most_005=Fraction(primary["tail"]) <= Fraction(1, 20),
        panels=panels,
    )


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=1))
