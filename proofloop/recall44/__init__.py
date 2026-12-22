"""A paid stopping experiment over the frozen v43 controller."""

# Import the archived stack once, before nested submodules increase Windows spawn depth.
import numpy, sklearn, ioh, networkx
from ..observe43 import blind as archived
