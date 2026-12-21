"""Secondary intervention. Ask for actions by meaning and reverse their presentation."""

from . import initiative37 as env
from .initiative37 import *


def experiment(cache, live=False):
    path = SRC / "names37.json"
    book = {} if live else read(path)["samples"]
    report = {}
    menu = {
        "STOP": "retain champion and stop",
        "PROBE": "test postponing action, 432 extra evaluations per alternative",
        "BUILD": "invent and test a new move, a model call and at least 432 evaluations",
    }

    def wrap(folder, log, key, msg, seed, cap, temp):
        original = request(folder, log, key, msg, seed, cap, temp)
        if key.startswith("decide"):
            head = msg.split("0 means")[0]
            codes = json.loads(msg.rsplit("from ", 1)[1][:-1])
            names = [list(menu)[i] for i in codes]
            actions = []
            for orient, order in enumerate([names, names[::-1]]):
                question = (
                    head
                    + " ".join(k + " means " + menu[k] + "." for k in order)
                    + " Return a JSON array with one action name chosen from "
                    + json.dumps(order)
                    + "."
                )
                txt = request(
                    LIVE_EXT if live else None,
                    book,
                    "name" + str(orient) + key,
                    question,
                    seed,
                    cap,
                    temp,
                )
                try:
                    a = json.loads(
                        txt.strip().removeprefix("```json").replace("```", "").strip()
                    )
                    if type(a) != list or len(a) != 1 or a[0] not in order:
                        raise ValueError()
                    actions.append(a[0])
                except ValueError:
                    actions.append("invalid")
            report[key] = dict(
                picks=actions,
                qualified=actions[0] == actions[1] and actions[0] in names,
            )
            print(key, report[key], flush=True)
        return original

    with override.object(env, "request", wrap):
        choices37(cache)
    put(path, dict(samples=book, report=report))


if __name__ == "__main__":
    experiment(Path(sys.argv[1]), len(sys.argv) > 2)
