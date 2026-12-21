"""Parse the pinned space-delimited Spector file using the frozen numeric reader."""
import sys
from pathlib import Path
from hashlib import sha256
from unittest.mock import patch
from .reach_context import confirm, blind

standard = blind.numeric
PIN = "b10d108ba3fa96b27e8bb771aca9ce148aa1fde9ba0c9d80ba384b851b6e6192"


def spaces(key, raw):
    if key == "spector":
        if sha256(raw).hexdigest() != PIN:
            raise ValueError("Spector input changed")
        rows = [line.split() for line in raw.splitlines()]
        if len(rows) != 33 or any(len(row) != 5 for row in rows):
            raise ValueError("Spector schema")
        raw = b"\n".join(b",".join(row) for row in rows)
    return standard(key, raw)


if __name__ == "__main__":
    with patch.object(blind, "numeric", spaces):
        confirm(Path(sys.argv[1]))
