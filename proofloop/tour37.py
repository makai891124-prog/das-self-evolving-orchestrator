"""Route-only capacity amendment. All solver arms see the same six locked city sets."""

from .options.blind import panel, override, Path, sys
from .summit import program

if __name__ == "__main__":
    with override.object(program, "LIMIT", 512):
        panel("routes", Path(sys.argv[1]))
