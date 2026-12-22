"""Recompute a historical domain on a clean runner."""

from .stream import *

if __name__ == "__main__":
    tag = sys.argv[1]
    folder = Path(sys.argv[2])
    folder.mkdir(exist_ok=True, parents=True)
    saved = read(HERE / "meter.json")["parts"]
    for part in parallel(worker, [((tag, b), folder) for b in (0, 1)]):
        assert part in saved, part
        print("HIST44", part["tag"], part["b"], part["sha"], flush=True)
