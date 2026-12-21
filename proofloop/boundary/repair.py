"""Repair invalid programs from unit tests. Select with observed continuation returns separately."""

from .lab import *

TASKS2 = {
    "mass": "def mass(y) takes a list of integers between 0 and 100, length 12 to 17. Return a list of strictly positive INTEGER weights. Example: [0,50,100] should give three decreasing positive weights. All equal inputs should give a uniform list of positive weights. A lower value should get a HIGHER weight. No exceptions. Use one short list comprehension.",
    "check": "def check(y,p) takes two equal-length integer lists, the true individual losses and their predicted values. Produce a single integer prediction error statistic to compare against counterfactual labels. A small score when accurate. Integer, never Boolean.",
    "cue": "def cue(y) takes a list of 12 integer losses, one per time. Return one integer signal sensitive to whether the last few observations are improving. Reverse temporal order of [6,5,4,3,2,1] should change the answer.",
    "policy": "def policy(y,d) takes a list of losses and one of distances. Both have 12 integers from 0 to 100. Return one integer measure of association between distance and loss. A constant sequence has no dependence. Output an integer.",
}


def repair(new=None):
    if new:
        from orchestrator.adapt_history import local_request

        new.mkdir(parents=True, exist_ok=True)
    arc = {} if new else read(HERE / "corrections.json")
    h = lab(new)
    for j in range(4):
        for t, (k, msg) in enumerate(TASKS2.items()):
            history = h[k]
            key = k + str(j + 6)
            if j % 2:
                msg += (
                    "\nPrior attempt and score: "
                    + str(history[-1])[:510]
                    + "\nFix the failure or try a new statistic."
                )
            msg += "\nOutput only one integer Python function. Keep it simple."
            params = dict(
                system=SYSTEM,
                prompt=msg,
                seed=679116 + j * 4 + t,
                cap=190,
                temperature=0.14 + 0.18 * j,
            )
            digest = hashlib.sha256(
                json.dumps(params, sort_keys=True).encode()
            ).hexdigest()
            if new:
                p = new / (key + ".json")
                s = local_request(
                    p, SYSTEM, msg, params["seed"], 190, params["temperature"]
                ).replace("\r", "")
                arc[key] = dict(text=s, utc=read(p)["utc"], digest=digest)
            if arc[key]["digest"] != digest:
                raise ValueError("drift " + key)
            s = arc[key]["text"]
            try:
                score, info = grade(k, s)
            except Exception as exc:
                score, info = -1, type(exc).__name__ + ":" + str(exc)[:90]
            history.append([score, info, s])
            if new:
                print(key, score, flush=True)
                (new / "after.json").write_text(json.dumps(h))
    if new:
        put(new / "corrections.json", arc)
    return h


if __name__ == "__main__":
    result = repair(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
    print({k: [row[0] for row in v] for k, v in result.items()})
