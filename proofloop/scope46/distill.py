"""Program selection by held-out decision value. No task identifier enters the deployed router."""

from ..merge46 import blind as first
from ..merge46.route import *
from .. import review46 as report
from collections import defaultdict

STORE = Path(__file__).parent
MENU = {
    "read": 0,
    **{f"at{i}m{m}": m * 4 ** (4 - i) for i in range(5) for m in (1, 2, 3)},
    "clock": 68,
}
EXPERTS = [*MENU, "shared", "full", "reach", "ceiling", "coarse", "without_model"]


def predicates():
    rules = [("constant",), ("shape",), ("rank",), ("pair",), ("active",), ("exact",)]
    for j in range(93):
        # A family of scale levels, including the sign of directional effects.
        for cut in (-16, -8, -4, -2, -1, 0, 1, 2, 4, 8, 16, 32):
            rules.append(("bit", j, cut))
    return rules


@lru_cache(None)
def program():
    return read(HERE / "transfer.json")["program"]


def encode(key, r, x):
    kind = key[0]
    if kind == "constant":
        return 0
    if kind == "bit":
        return int(x[key[1]] > key[2])
    if kind == "shape":
        return tuple(x[17:23])
    if kind == "rank":
        return (x[0], *r)
    if kind == "pair":
        return (x[0], *r, *x[17:23])
    if kind == "active":
        return tuple(
            i
            for i, (t, j, u, d, m) in enumerate(program())
            if t in (None, 0) and int(x[j] > u) == d
        )
    if kind == "exact":
        return tuple(x)
    raise KeyError(kind)


def scoretable():
    assert report.run() == read(SRC / "review46.json")
    table, _ = report.unpack()
    out = []
    for (t, k), items in table.items():
        domain = report.TAGS.index(t)
        for z in items:
            for arm in report.ARMS:
                q = z[arm]
                if not q["root"]:
                    continue
                w, l = int(q["win"], 16), int(q["loss"], 16)
                labels = []
                for name in EXPERTS:
                    c = MENU[name] if name in MENU else q["codes"][name]
                    value = report.value(w, l, c)
                    upper = report.bound(w, l, c, 1)
                    labels.append([value, upper, int(upper > 0)])
                out.append(
                    (domain, q["r"], q["root"], labels, [t, k, z["i"], z["j"], arm])
                )
    return out


def keystr(k, r, x):
    return json.dumps(encode(k, r, x), separators=(",", ":"))


def select(model, r, x):
    return model["table"].get(keystr(model["key"], r, x), model["fallback"])


def model_for(records, key, target, menu):
    vals = defaultdict(lambda: np.zeros(len(menu), dtype=int))
    total = np.zeros(len(menu), dtype=int)
    for d, r, x, y, s in records:
        z = np.asarray(y, dtype=int)[menu, target]
        vals[keystr(key, r, x)] += z
        total += z
    root = int(total.argmax())

    def winner(a):
        return root if a[root] == max(a) else int(a.argmax())

    return dict(
        key=list(key),
        fallback=EXPERTS[menu[root]],
        table={
            k: EXPERTS[menu[winner(a)]] for k, a in vals.items() if winner(a) != root
        },
        cells=len(vals),
    )


def assess(records, model):
    actual = []
    bad = None
    for d, r, x, y, s in records:
        j = EXPERTS.index(select(model, r, x))
        actual.append(y[j])
        if y[j][0] < 0 and not bad:
            bad = s
    A = np.array(actual)
    return dict(result=counts(A[:, 0]), first=counts(A[:, 1]), injury=bad)


def fit(records):
    D = np.asarray([z[0] for z in records], int)
    n = len(D)
    domains = sorted(set(D))
    Y = np.array([z[3] for z in records], dtype=np.int32)
    dim = len(EXPERTS)
    U = len(report.TAGS)
    table = np.zeros((U, dim, 3), dtype=np.int32)
    np.add.at(table, D, Y)
    held = table.sum(0) - table
    keys = predicates()
    selectors = {
        "net": (0, dim),
        "upper": (1, dim),
        "reach": (2, dim),
        "tools_off": (0, len(MENU)),
    }
    best = {}
    control = {}
    log = []
    seen = set()
    X = np.array([z[2] for z in records])
    for key in keys:
        if key[0] == "bit":
            C = (X[:, key[1]] > key[2]).astype(int)
            if C.min() == C.max():
                continue
        else:
            idx = {}
            C = np.array(
                [
                    idx.setdefault(encode(key, r, x), len(idx))
                    for d, r, x, y, s in records
                ],
                int,
            )
        identity = C.tobytes()
        if identity in seen:
            continue
        seen.add(identity)
        size = int(C.max()) + 1
        sums = np.zeros((size, U, dim, 3), dtype=np.int32)
        np.add.at(sums, (C, D), Y)
        training = sums.sum(1)[:, None, :, :] - sums
        item = dict(key=list(key), cells=size)
        for name, (h, width) in selectors.items():
            gain = training[:, :, :width, h]
            fallback = held[:, :width, h].argmax(axis=1)
            chosen = gain.argmax(axis=2)
            a, b = np.indices((size, U))
            chosen = np.where(
                gain[a, b, fallback] >= gain[a, b, chosen], fallback, chosen
            )
            values = sums[a, b, chosen].sum(axis=0)
            pay = values[:, h]
            # A distinction is challenged by the task family most favorable to it.
            if key[0] == "constant":
                control[name] = pay.copy()
            dif = pay - control[name]
            remaining = int(dif.sum() - max(0, dif.max()))
            total = int(dif.sum())
            item[name] = [remaining, total, int(pay.sum())]
            order = (remaining, total, -size)
            if name not in best or order > best[name][0]:
                best[name] = (order, key, values[domains].tolist())
        log.append(item)
    models = {}
    for name, (order, k, perdomain) in best.items():
        h, width = selectors[name]
        obj = model_for(records, k, h, list(range(width)))
        obj.update(excluding_domain=perdomain, bound=list(order[:2]))
        models[name] = obj
    for name, k in (
        ("constant", ["constant"]),
        ("pair", ["pair"]),
        ("exact", ["exact"]),
        ("shape", ["shape"]),
    ):
        models[name] = model_for(records, k, 0, list(range(dim)))
    return models, log


def train():
    records = scoretable()
    models = {}
    history = []
    for i in range(5):
        block = [r for r in records if r[0] % 5 == i]
        data = [r for r in records if r[0] % 5 <= i]
        pre = {name: assess(block, model) for name, model in models.items()}
        models, log = fit(data)
        h = dict(i=i, n=len(data), pre=pre, model=models["net"], alternatives=len(log))
        history.append(h)
        print(
            "BORROW46",
            i,
            len(data),
            pre.get("net"),
            models["net"]["key"],
            models["net"]["bound"],
            flush=True,
        )
    put(
        STORE / "distinctions.json",
        dict(menu=EXPERTS, history=history, models=models, search=log),
    )


if __name__ == "__main__":
    train()
