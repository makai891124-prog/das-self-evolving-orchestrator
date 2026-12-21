"""Third-party instances. No objective is queried by importing this module."""

from .study import *
from urllib.request import urlopen
from math import hypot
from hashlib import sha1
import time

REV32 = "57e73472ac2bdf64562b0c1cafa058395591da0a"
FILES = {
    "berlin52": "6f35791803ec9ecb9d9c8ead3123dbc272816881",
    "eil51": "543d1013c14cb0865794b7a2f80163c4e8a413f0",
    "eil76": "80ae9b96fa806a5555c2dab4c96cbb74d478fd25",
    "kroA100": "05ebae994acd0e1425ad5bd289fa92bc7abf444c",
    "pr76": "ec1e7d4f55fa535174b6cbd59f7133ad4c29af24",
    "st70": "e3abfde7cdc0299906703673a91465b0d3d1c567",
}
NEW_GRAPHS = (
    "frucht_graph",
    "chvatal_graph",
    "dodecahedral_graph",
    "tutte_graph",
    "icosahedral_graph",
    "truncated_cube_graph",
)
PANELS = ("bits", "bbob", "cuts", "routes")


def load_tours(cache):
    cache.mkdir(parents=True, exist_ok=True)
    for name, blob in FILES.items():
        fn = cache / (name + ".tsp")
        if not fn.exists():
            url = f"https://raw.githubusercontent.com/rhgrant10/tsplib95/{REV32}/archives/problems/tsp/{name}.tsp"
            for j in range(4):
                try:
                    raw = urlopen(url, timeout=40).read(100000)
                    break
                except OSError:
                    if j == 3:
                        raise
                    time.sleep(2 + j)
        else:
            raw = fn.read_bytes()
        if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != blob:
            raise ValueError("file drift " + name)
        if not fn.exists():
            fn.write_bytes(raw)
        head, coords = raw.decode("latin1").split("NODE_COORD_SECTION", 1)
        if "EUC_2D" not in head:
            raise ValueError("metric")
        pts = []
        for row in coords.split("EOF")[0].strip().splitlines():
            idx, x, y = row.split()
            if int(idx) != len(pts) + 1:
                raise ValueError("city IDs")
            pts.append((float(x), float(y)))
        if len(pts) != int(re.search(r"DIMENSION\s*:\s*(\d+)", head)[1]):
            raise ValueError("dimension")
        yield name, pts


class Tour(Black):
    def __init__(self, cities, seed):
        self.d = len(cities)
        c = cities[:]
        Random(seed).shuffle(c)
        self.dist = [[int(hypot(x - u, y - v) + 0.5) for u, v in c] for x, y in c]
        self.reset()

    def reset(self):
        self.n = 0

    def buy(self, x):
        if len(x) != self.d:
            raise ValueError("tour length")
        self.n += 1
        route = sorted(range(self.d), key=lambda k: x[k])
        return sum(self.dist[u][v] for u, v in zip(route, route[1:] + route[:1])), x

    def finish(self, paid):
        if self.n != 18 or len(paid) != 18:
            raise ValueError("cost")
        return min(y for y, _ in paid) / self.d


def schedule(tag, cache, off):
    # Each history is purchased once. Pay the extra restart before evaluating its return.
    if tag == "routes":
        families = list(load_tours(cache))
    elif tag == "cuts":
        families = [(k, None) for k in NEW_GRAPHS]
    elif tag in ("bits", "bbob"):
        families = [(i, None) for i in (FIDS if tag == "bits" else range(1, 25))]
    else:
        raise ValueError("unknown domain")
    for j, (name, cities) in enumerate(families):
        for v in range(2 if tag in ("bits", "bbob") else 4):
            seed = 5220000 + 100000 * PANELS.index(tag) + j * 1000 + v * 50

            def task(changed):
                if tag == "routes":
                    return Tour(cities, seed + changed)
                if tag == "cuts":
                    return Cut(name, seed + changed)
                if tag == "bits":
                    return Bits(name, [36, 64][v], 91 + v * 2 + changed)
                return Black(name, [6, 11][v], 101 + 2 * v + changed)

            def make(s, changed, rev):
                obj = task(changed)
                d = 11 if tag == "bbob" and v else 6 if tag == "bbob" else obj.d
                return tag, str(name), off, obj, choices(d, s, off), rev

            history = make(seed, 0, False)
            for regime in (0, 1):
                batch = [make(seed + 1 + k, regime, bool(k % 2)) for k in range(4)]
                extras = [make(seed + 12 + k, regime, bool(k % 2)) for k in range(4)]
                yield str(name), v, regime, history, batch, extras
