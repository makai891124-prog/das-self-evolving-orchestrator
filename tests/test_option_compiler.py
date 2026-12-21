from importlib.util import find_spec
from random import Random
import unittest

if find_spec("z3"):
    from proofloop.compile_options import (
        DIR,
        compile_program,
        projected,
        read,
        features,
    )


@unittest.skipUnless(find_spec("z3"), "requires historical dependencies")
class Compiler(unittest.TestCase):
    def test_extremes(self):
        axes = tuple(range(5, 12))
        rng = Random(261743)
        for i, j in ((0, 0), (0, 2), (1, 1), (2, 2), (3, 2)):
            codes = set(projected(i, j, axes))
            for _ in range(150):

                def history(n):
                    return [0] + sorted(
                        rng.choices(
                            [0, 1, 2, 3, 4, 499999, 524288, 999999, 1000000], k=n
                        )
                    )

                f = features((0,) * 5, history(i), history(j))
                self.assertIn(tuple(f[a] for a in axes), codes)

    def test_retain_paid_choices(self):
        visible = read(DIR / "rule.json")["True"]["primary"]
        hidden = read(DIR / "redacted.json")["True"]["primary"]
        ctx = (0, -1, 0, 1, 20)
        self.assertEqual(len(compile_program(visible)(ctx)), 21)
        self.assertNotIn((1, 1), compile_program(hidden)(ctx))
