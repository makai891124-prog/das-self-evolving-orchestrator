"""Intervene on option labels in exactly the same seven decision contexts."""

from . import initiative37 as env
from .initiative37 import *


def compare(cache, live=False):
    path = SRC / "relabel37.json"
    book = {} if live else read(path)["samples"]
    mapping = {0: 2, 1: 0, 2: 1}
    reverse = {v: k for k, v in mapping.items()}
    report = {}

    def value(txt):
        try:
            a = json.loads(
                txt.strip().removeprefix("```json").replace("```", "").strip()
            )
            if type(a) == list and len(a) == 1 and type(a[0]) == int:
                return a[0]
        except ValueError:
            pass
        return -1

    def wrapped(folder, log, key, msg, seed, cap, temp):
        raw = request(folder, log, key, msg, seed, cap, temp)
        if key.startswith("decide"):
            head, tail = msg.rsplit("from ", 1)
            allowed = json.loads(tail[:-1])
            for i in range(3):
                head = head.replace(str(i) + " means", "K" + str(i) + " means")
            import re

            head = re.sub(
                "K([012]) means", lambda m: str(mapping[int(m[1])]) + " means", head
            )
            alt = head + "from " + str([mapping[t] for t in allowed]) + "."
            txt = request(
                LIVE_EXT if live else None, book, "rotate" + key, alt, seed, cap, temp
            )
            a = value(raw)
            b = reverse.get(value(txt), -1)
            report[key] = dict(
                allowed=allowed,
                before=a,
                after=b,
                same=a == b,
                valid=a in allowed and b in allowed,
            )
        return raw

    with override.object(env, "request", wrapped):
        choices37(cache)
    print(report)
    put(path, dict(samples=book, report=report))


if __name__ == "__main__":
    compare(Path(sys.argv[1]), len(sys.argv) > 2)
