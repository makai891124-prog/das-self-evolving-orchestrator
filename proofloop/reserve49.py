"""Second v49 confirmation. Reuse the frozen construction and the same structural checks."""

from . import panels49 as first

SIZES = dict.fromkeys(first.SIZES, 3)
identity, key, unused, labels = first.identity, first.key, first.unused, first.labels


def build(tag, i, b, c, seed):
    return first._build(tag, i, b, c, seed, 1)


def fresh(tag, b, off, flip):
    yield from first._fresh(tag, b, off, flip, 1)


def audit():
    return first._audit(1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard assertion checks.")
    print(audit())
