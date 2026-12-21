"""Compute two paired codes independently, without access to the Windows answer files."""

from .refute.blind import *
from .replay38 import learn, validated


def fingerprint(rows):
    return sha256(
        json.dumps(rows, sort_keys=True, separators=(",", ":")).encode("ascii")
    ).hexdigest()


def pair38(tag, batch, off):
    assert seal() == read(HOME / "freeze.json")
    cfg = read(HOME / "chosen.json")
    heads = read(HOME / "heads.json")
    model = read(ROOT37 / "weights.json")["snapshots"][-1]
    prior = {}
    with override.object(learn, "checked", validated):
        for flip in [False] if tag == "bbob" else [False, True]:
            k = f"{batch}_{int(off)}_{int(flip)}"
            data = blocks(tag, batch, off, flip, prior, cfg, heads, model)
            print("REPLAY38", tag, k, fingerprint(data), flush=True)


if __name__ == "__main__":
    tag = sys.argv[1]
    batch = int(sys.argv[2])
    for off in sys.argv[3:]:
        pair38(tag, batch, bool(int(off)))
