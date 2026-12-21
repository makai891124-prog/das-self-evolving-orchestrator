"""Change the calling convention after repeated rejection. No verdict labels."""

from .challenge import *


def discover(live=False):
    data = [
        v["results"]["comparison"]
        for v in read(ROOT / "repairs.json").values()
        if "comparison" in v["results"]
    ]
    book = {} if live else read(ROOT / "standards.json")
    log = {}
    for i in range(4):
        k = "standard" + str(i)
        task = (
            "Output only Python code def standard(w,l,t,u,v,r): followed by one return statement, returning a boolean. Design your own criterion for whether to adopt a change. w,l,t are integer wins, losses, ties against the fixed reference in stable trials. u,v,r are integer wins, losses, ties after environmental changes. Equal costs. Only use integer comparisons, and, or, +, -, *. No division. No helper functions, imports or lists. Previous list interface led to eight execution errors. Previous observations "
            + str(log)[-450:]
            + " Try a distinct principle."
        )
        src = request(
            LIVE if live else None, book, k, task, 83554 + i, 159, 0.24 + 0.17 * i
        )
        try:
            f = decode(src, "standard")
            values = [interpret(f, *a, *b) for a, b in data]
            if not all(type(a) == bool for a in values):
                raise ValueError("bool required")
            res = dict(inputs=data, accepted=values)
        except Exception as e:
            res = dict(error=type(e).__name__ + " " + str(e)[:54])
        log[k] = dict(role="standard", results=res)
        print(k, res, flush=True)
    put(ROOT / "standards.json", book)
    put(ROOT / "judgments.json", log)


if __name__ == "__main__":
    discover(len(sys.argv) > 1)
