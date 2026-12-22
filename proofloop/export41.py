"""Serialize integers only after the sealed decision and its comparisons have returned."""

from .scope41 import blind
from unittest.mock import patch
import sys
import numpy as np

judge = blind.judge41


def export(*args, **kwargs):
    result = judge(*args, **kwargs)
    for field in ("hit", "wins"):
        if isinstance(result[field], np.integer):
            result[field] = int(result[field])
    return result


if __name__ == "__main__":
    with patch.object(blind, "judge41", export):
        blind.run41(sys.argv[1], int(sys.argv[2]))
