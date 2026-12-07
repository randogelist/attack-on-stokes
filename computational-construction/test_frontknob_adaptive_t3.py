"""Prepared analytic controls for ADAPTIVE_TUBE_V1. Not executed."""
import unittest
from fractions import Fraction as F
from pathlib import Path

from frontknob_rational_t3 import decode_json, Invalid, nonlinear, state
from frontknob_adaptive_t3 import check_sector, check_tube, geometry, root_box, SMALL


class AdaptiveCertificateControls(unittest.TestCase):
    def test_known_small_sector(self):
        path = Path(__file__).parent / "fixtures" / "adaptive_small_sector.json"
        cert = decode_json(path.read_bytes())
        out = check_sector(0, "1/256", cert)
        self.assertEqual(out["tube_leaves"], 1)
        self.assertEqual(F(out["global_action_upper"]), SMALL**4/2)
        # Exact same leaf also certifies any finite horizon by the tail.
        self.assertEqual(check_sector(100, "1/256", cert)["R"], 1)
        # It must NOT certify the integer sector m=1.
        with self.assertRaises(Invalid):
            check_sector(0, 1, cert)

    def test_root_cannot_be_excluded(self):
        with self.assertRaises(Invalid):
            check_sector(0, 1, {"N": 0, "R": 1, "nodes": [{"kind":"exclude"}]})

    def test_incomplete_cover(self):
        with self.assertRaises(Invalid):
            check_sector(0, 1, {"N": 1, "R": 1,
                                "nodes": [{"kind":"split", "coord":0}]})

    def test_root_radius(self):
        keys, box = root_box(1, F(1))
        lower, center, rad2 = geometry(1, F(1), keys, box)
        self.assertEqual(lower, 0)
        self.assertEqual(center, {})
        self.assertEqual(rad2, F(1, 2))

    def test_zero_block_with_nonzero_incoming_error(self):
        block = {"V": 0, "E": "1/2048", "r": 0, "q": "1/16",
                 "knots": [[0, []], ["1/256", []]]}
        self.assertEqual(check_tube(0, 1, {}, F(1,4096), [block]), F(1,256))
        block["E"] = "1/4096"
        with self.assertRaises(Invalid):
            check_tube(0, 1, {}, F(1,4096), [block])

    def test_nonzero_small_terminal_state(self):
        a = state([[1,0,0,0,0,"1/2048",0,0,0]])
        self.assertEqual(check_tube(0, 1, a, F(0), []), 0)

    def test_full_nonlinear_support(self):
        a = state([[1,0,0,0,0,1,0,0,0], [0,1,0,0,0,0,0,1,0]])
        self.assertNotIn((1,1,0), a)
        self.assertIn((1,1,0), nonlinear(a))


if __name__ == "__main__":
    unittest.main()
