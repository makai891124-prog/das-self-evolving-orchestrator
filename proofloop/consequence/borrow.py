"""Generate recourse programs after the cheap rollout fails to bind the resource cap."""

from .lab import *


def borrow(src, x, u, v):
    z = run(code(src, "recover"), x, u, v)
    if type(z) != int or not 0 <= z <= 6:
        raise ValueError("need 0..6 inclusive")
    return z


def invent(dest=None):
    if dest:
        from orchestrator.adapt_history import local_request

        dest.mkdir(parents=True, exist_ok=True)
    bank = {} if dest else read(HERE / "recourse.json")
    past = []
    for i in range(7):
        hint = "" if not past else " Last test: " + str(past[-1][1])[:200]
        msg = (
            "Historical [class,count,gain,repair calls,subsequent improvement sacrificed] "
            + str(examples())
            + ". A costly rescue can make the next task worse. Write def recover(x,u,v): for a paired experiment. x is ONE integer improvement of a first task after 6 queries (0 means no progress, 1000 means a full starting range). u and v are positive integer CPU costs per call of original and alternative solver. Return one integer from 0 to 6: how many of the next task's six calls to divert to try the alternative on this task. No hidden labels. Explore different evidence or cost tradeoffs. No /, no float or import. "
            + hint
            + " Only code."
        )
        key = str(i)
        args = SYSTEM, msg, 198910 + i, 165, 0.12 + 0.11 * i
        digest = sha256(json.dumps(args).encode()).hexdigest()
        if dest:
            path = dest / (key + ".json")
            text = local_request(path, *args).replace("\r", "")
            bank[key] = dict(text=text, sha=digest, utc=read(path)["utc"])
        if bank[key]["sha"] != digest:
            raise ValueError("recourse drift")
        s = bank[key]["text"]
        try:
            r = [
                borrow(s, x, u, v)
                for x in [0, 1, 5, 100, 500, 1000, 1000000]
                for u, v in [(10, 280), (280, 10), (75, 75)]
            ]
            res = dict(
                outputs=sorted(set(r)), cost_changing=r[:3], progress_changing=r[::3]
            )
        except Exception as e:
            res = dict(error=type(e).__name__ + " " + str(e)[:50])
        past.append((s, res))
        if dest:
            print(key, res, flush=True)
    if dest:
        put(dest / "recourse.json", bank)
    return past


if __name__ == "__main__":
    d = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    put((d or HERE) / "refunds.json", invent(d))
