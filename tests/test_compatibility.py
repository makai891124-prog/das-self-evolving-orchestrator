from horizon10.compatibility import compatible, transverse, census, independent
from pathlib import Path
import unittest
import json


class Residual(unittest.TestCase):
    def test_triangle(self):
        # pairwise conflicts with no global cell
        masks = (3, 5, 6)
        self.assertEqual(compatible(masks), 1)
        self.assertEqual(transverse(masks), 2)
        self.assertEqual(transverse(()), 0)
        self.assertEqual(compatible([]), 0)

    def test_two_lines(self):
        x = tuple((i // 10 + i % 10) % 10 for i in range(100))
        free = sum((1 << (11 * i)) | (1 << (10 * i + (i + 1) % 10)) for i in range(10))
        self.assertEqual(census(x, x, free), {20: 1})
        self.assertEqual(independent(x, x, free), {20: 1})

    def test_residual_counts(self):
        raw = json.loads(
            (
                Path(__file__).resolve().parents[1] / "horizon10/compatibility.json"
            ).read_bytes()
        )
        self.assertEqual(len(raw), 7)
        rows = [r for z in raw for r in z["profile"]]
        self.assertEqual(sum(f for k, n, m, h, f in rows), 880)
        self.assertEqual(sum(f for k, n, m, h, f in rows if n > m), 266)
        self.assertEqual(sum(f for k, n, m, h, f in rows if h > m), 59)
        for z in raw:
            self.assertEqual(z["smaller"]["solutions"], [])
            self.assertEqual(len(z["maximal_size"]), 1)
            best = z["maximal_size"][0]
            self.assertEqual(best["count"], 8400 if z["h"] else 36)
            self.assertEqual(max(map(int, best["scores"])), 285 if z["h"] else 291)
