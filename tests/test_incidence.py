import unittest
from incidence.lines import *


class Boundary(unittest.TestCase):
    def test_alignment(self):
        for w in json.loads((HERE / "corners.json").read_bytes())["wedges"]:
            triple = [tuple(map(int, s)) for s in w["digits"]]
            self.assertEqual(check(triple), 10)
            self.assertEqual(tuple(q[::10] for q in triple), BORDERS)
            self.assertTrue(all(q[:10] == ID for q in triple))
            self.assertEqual(
                sorted(pairs(a, b) for a, b in combinations(triple, 2)),
                [w["quality"], 100, 100],
            )
        self.assertEqual(len(list(joint(*BORDERS[1:], *BORDERS[1:]))), 4)

    def test_obstruction(self):
        sq, edges = graph()
        self.assertEqual(len(list(lines(sq[245], sq[329]))), 1)
        self.assertFalse(list(lines(sq[329], sq[447])))
        masks = list(lines(sq[4016], sq[5027]))
        self.assertEqual(len(masks), 3)
        self.assertTrue(all(a & b for a, b in combinations(masks, 2)))
        for mask in masks:
            cells = [i for i in range(100) if mask >> i & 1]
            for key in [
                lambda x: x % 10,
                lambda x: x // 10,
                sq[4016].__getitem__,
                sq[5027].__getitem__,
            ]:
                self.assertEqual(sorted(map(key, cells)), list(ID))

    def test_projection(self):
        # The relative permutation test must survive simultaneous transposition.
        sq, _ = graph()
        neighbors = [set() for q in sq]
        neighbors[245] = {185, 329}
        other = [tuple(q[10 * j + i] for i in ID for j in ID) for q in sq]
        self.assertEqual(scan(other, neighbors)["wedges"][0]["quality"], 60)
