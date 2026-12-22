"""Infer a representation change from transformed paid cases, then compare controllers before opening targets."""

from .route import *


def detect():
    tests = []
    for tag in AREAS:
        if tag == "bbob":
            continue
        for idx, tape, obs in old_cases(tag, 0, False):
            a = tape.start
            reflected = [(y, tuple(-u for u in z)) for y, z in a]
            for t in (0, 3, 9):
                opts = tape.menu(a, t)
                ids = list(range(7))
                reflected_opts = [tuple(-u for u in z) for z in opts]
                x = sense(a, opts, ids, t)
                y = sense(reflected, reflected_opts, ids, t)
                tests.extend(zip(x, y))
            if idx[-1] == 2:
                break
    flipped = []
    for j in range(16):
        if not all(a[j] == b[j] for a, b in tests):
            assert all(a[j] == -b[j] for a, b in tests)
            flipped.append(j)
    return flipped, len(tests)


def guard41(folder):
    fields, n = detect()
    keep = [j for j in range(16) if j not in fields]
    even = []
    logs41 = []
    candidates = ["full", "mask", "base", "stable"]
    for b in range(4):
        rows = logs(folder, b)
        X = []
        Y = []
        report = [Counter(), Counter()]
        for d in rows:
            for x, y in d["rows"]:
                X.extend(x)
                Y.extend(y)
                if not b:
                    continue
                for side in [0, 1]:
                    alt = (
                        [
                            [(-v if j in fields else v) for j, v in enumerate(row)]
                            for row in x
                        ]
                        if side and d["idx"][0] != "bbob"
                        else x
                    )
                    mat = [inputs41(z) for z in alt]
                    for name in candidates:
                        model = even if name == "stable" else heads41()[name][:b]
                        v = use41(model, mat)
                        report[side][name] += int(y[v] > y[0]) - int(y[v] < y[0])
        even.append(induce(X, Y, keep))
        print(b, report, flush=True)
        logs41.append(report)
    scores = {
        name: [sum(entry[j][name] for entry in logs41) for j in [0, 1]]
        for name in candidates
    }
    choice = max(candidates, key=lambda name: (min(scores[name]), sum(scores[name])))
    print(fields, scores, choice)
    put(
        HOME41 / "guard.json",
        dict(
            reversed=fields,
            pairs=n,
            logs=logs41,
            scores=scores,
            choice=choice,
            stable=even,
        ),
    )


@lru_cache(None)
def guard():
    return read(HOME41 / "guard.json")


class Controller(Route41):
    def choose(self, a, t, opts):
        if self.mode in ("first", "random", "mask"):
            return super().choose(a, t, opts)
        good = choices41(self.tape, a, t, opts)
        if not good:
            return self.tape.default
        if len(good) == 1:
            return good[0]
        sig = (tuple(a[len(self.tape.start) :]), self.mode == "static")
        if sig not in self.cache:
            X = sense(self.tape.start if self.mode == "static" else a, opts, good, t)
            self.cache[sig] = X
        X = self.cache[sig]
        if self.mode == "attack":
            X = turn41(X, target41(), t)
        name = (
            self.mode if self.mode in ("full", "base", "stable") else guard()["choice"]
        )
        model = guard()["stable"] if name == "stable" else heads41()[name]
        mat = [inputs41(x) for x in X] if name == "full" else X
        k = use41(model[: self.stage], mat)
        if self.mode == "shuffle":
            k = perm41(lib41()["control"], len(good), t)[k]
        return good[k]


if __name__ == "__main__":
    guard41(Path(sys.argv[1]))
