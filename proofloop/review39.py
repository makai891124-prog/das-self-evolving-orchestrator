"""Grade all arms under the same call budget and keep the negative controls separate."""

from pathlib import Path
import json
from collections import Counter
from hashlib import sha256

ROOT = Path(__file__).parent
STUDY = ROOT / "joint"
TYPES = ("bits", "bbob", "cuts", "digits", "balance")


def load(p):
    return json.loads(p.read_bytes())


def count(xs):
    c = Counter(xs)
    assert set(c) <= {-1, 0, 1}
    return [c[1], c[-1], c[0]]


def summarize(rows):
    paid = Counter()
    menus = Counter()
    for r in rows:
        paid.update({k: r["cost"][k] for k in ("extra", "fallback", "improvements")})
        paid.update(
            reclaimed=r["cache3"],
            direct=int(r["cost"]["winner"] == 1),
            random=int(r["cost"]["winner"] == -1),
            improved=r["upgrade"],
        )
        assert 0 <= r["cost"]["fallback"] <= r["cost"]["extra"] <= 54
        if r["next"]:
            menus.update(
                {k: r["next"][k] for k in r["next"] if k not in ("gain", "information")}
            )
            assert not r["next"]["random_first"]
            if r["next"]["joint"]:
                assert (
                    r["next"]["first_win"]
                    and r["next"]["gain"] == r["next"]["information"] == 1
                )
        if r["h"] == 3:
            assert r["delta"]["v37"] >= 0
        assert r["stage"][-1] == r["delta"]["v37"]
        assert r["delta"]["arm" + str(r["pick"])] == 0
    assert len(rows) % 4 == 0
    return dict(
        n=len(rows),
        groups=len(rows) // 4,
        calls=234 * len(rows) // 4,
        cost=paid,
        menu=menus,
        next={
            k: count(r["next"][k] for r in rows if r["next"])
            for k in ("gain", "information")
        },
        picks=Counter(str(r["pick"]) for r in rows),
        stages=[count(r["stage"][i] for r in rows) for i in range(4)],
        paired={k: count(r["delta"][k] for r in rows) for k in rows[0]["delta"]},
        bypass=count(r["no37"] for r in rows),
        oracle=count(r["oracle"] for r in rows),
    )


def review(verify=True):
    raw = {}
    remote = {}
    if verify:
        for v in load(STUDY / "remote.json").values():
            for t, k, d in v:
                assert (t, k) not in remote
                remote[t, k] = d
        assert len(remote) == 36
    examples = {}
    for t in TYPES:
        raw[t] = {}
        for batch in (0, 1):
            part = load(STUDY / (t + str(batch) + ".json"))
            for k, items in part.items():
                assert k.startswith(str(batch)) and k not in raw[t]
                if verify:
                    assert (
                        remote.pop((t, k))
                        == sha256(
                            json.dumps(
                                items, sort_keys=True, separators=(",", ":")
                            ).encode()
                        ).hexdigest()
                    )
                raw[t][k] = items
                for row in items:
                    label = [t, k, row["i"], row["j"]]
                    if row["next"].get("joint"):
                        examples.setdefault("joint_" + t, label)
                    if row["next"].get("gain") == -1:
                        examples.setdefault("lost_future_" + t, label)
                    if row["delta"]["frozen"] < 0:
                        examples.setdefault("feedback_harm_" + t, label)
    assert not remote
    result = {}
    for code in (0, 1):
        eligible = [t for t in TYPES if not code or t != "bbob"]
        panels = {
            k: summarize([r for t in eligible for r in raw[t][k]])
            for k in raw["bits"]
            if k.endswith(str(code))
        }
        domains = {
            t: summarize(
                [r for k, v in raw[t].items() if k.endswith(str(code)) for r in v]
            )
            for t in eligible
        }
        overall = summarize(
            [
                r
                for t in eligible
                for k, v in raw[t].items()
                if k.endswith(str(code))
                for r in v
            ]
        )
        result["mirror" if code else "native"] = dict(
            overall=overall, domains=domains, panels=panels
        )

    def net(g, k):
        a, b, _ = g["paired"][k]
        return a - b

    n = result["native"]
    tests = [
        "v37",
        "cache_random",
        "cache_local",
        "random",
        "local",
        "frozen",
        "scrambled",
        "original",
    ]
    gates = {k: all(net(p, k) > 0 for p in n["panels"].values()) for k in tests}
    gates["no_regression"] = all(net(p, "v37") >= 0 for p in n["domains"].values())
    gates["mirror"] = net(result["mirror"]["overall"], "v37") > 0
    routes = {k: net(n["overall"], k) for k in ["mute", "arm0", "arm1", "arm2", "arm3"]}
    return dict(
        **result,
        examples=examples,
        gates=gates,
        solver_pass=all(gates.values()),
        route_net=routes,
        route_pass=min(routes.values()) > 0
    )


if __name__ == "__main__":
    p = ROOT / "review39.json"
    d = review()
    if not p.exists():
        p.write_text(json.dumps(d, indent=1) + "\n", encoding="utf8")
    assert load(p) == d
    print(d["gates"], d["route_net"])
