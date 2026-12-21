"""Allow a 1-3 row filtered view to produce the same four fixed features as a full view."""

from .refute import learn
from .refute.blind import blind, call, override, sys

original = learn.checked


def validated(fn, e, role):
    if role != "feature" or len(e) == 4:
        return original(fn, e, role)
    v = call(fn, e)
    if (
        not 1 <= len(e) < 4
        or type(v) != list
        or len(v) != 4
        or not all(type(x) == int and abs(x) <= 20 for x in v)
    ):
        raise ValueError("invalid short report statistics")
    return tuple(v)


if __name__ == "__main__":
    with override.object(learn, "checked", validated):
        blind(sys.argv[1])
