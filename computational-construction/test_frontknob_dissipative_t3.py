"""Prepared controls for DISSIPATIVE_SOLENOIDAL_V1. Not executed."""
import unittest
from fractions import Fraction as F
from pathlib import Path
from frontknob_rational_t3 import Invalid, decode_json, norm2, dot, Z
from frontknob_adaptive_t3 import SMALL
from frontknob_dissipative_t3 import (
    VARIANT, signed_rate, scalar_upper, plane_basis,
    root_box, geometry, check_tube, check_sector,
)


class DissipativeControls(unittest.TestCase):
    def test_signed_rate(self):
        self.assertEqual(signed_rate(0),-1)
        self.assertEqual(signed_rate(F(13,15)),F(-2,15))
        self.assertEqual(signed_rate(2),1)
        self.assertEqual(signed_rate(3),F(9,4))

    def test_scalar_enclosures(self):
        self.assertEqual(scalar_upper(1,2,0,F(1,2)),2)
        self.assertEqual(scalar_upper(1,1,1,F(1,2)),3)
        self.assertEqual(scalar_upper(0,1,-2,F(1,4)),F(1,4))
        self.assertEqual(scalar_upper(F(1,140),0,F(-2,15),8),F(3,868))

    def test_compressed_geometry(self):
        modes,box = root_box(1,F(1))
        self.assertEqual(len(modes),13)
        self.assertEqual(len(box),52)
        lo,hi = box[0]
        box[0] = (hi/2,hi)
        lower,center,rad2 = geometry(1,F(1),modes,box)
        self.assertEqual(norm2(center,4),lower)
        self.assertTrue(all(dot(k,v)==Z for k,v in center.items()))
        self.assertIsNotNone(rad2)
        for k in ((1,0,0),(0,1,0),(0,0,1),(3,-2,7)):
            p,q = plane_basis(k)
            self.assertEqual(sum(a*b for a,b in zip(p,q)),0)
            self.assertEqual(sum(a*b for a,b in zip(p,k)),0)
            self.assertEqual(sum(a*b for a,b in zip(q,k)),0)

    def test_damping_fixture(self):
        path = Path(__file__).parent/"fixtures"/"dissipative_small_sector.json"
        cert = decode_json(path.read_bytes())
        out = check_sector(0,"1/100",cert)
        self.assertEqual(out["max_terminal_time"],"8")
        self.assertEqual(F(out["global_action_upper"]),8*F(1,120)**4+SMALL**4/2)
        T,_,e = check_tube(0,1,{},F(1,140),cert["nodes"][0]["blocks"])
        self.assertEqual(T,8)
        self.assertEqual(e,F(3,868))
        with self.assertRaises(Invalid):
            check_sector(0,1,cert)

    def test_strict_barrier(self):
        block = {"V":0,"E":"1/120","r":0,"knots":[[0,[]],[8,[]]]}
        with self.assertRaises(Invalid):
            check_tube(0,1,{},F(1,120),[block])

    def test_incomplete_and_wrong_variant(self):
        cert = {"variant":VARIANT,"N":1,"R":1,
                "nodes":[{"kind":"split","coord":0}]}
        with self.assertRaises(Invalid):
            check_sector(0,1,cert)
        cert["variant"] = "ADAPTIVE_TUBE_V1"
        with self.assertRaises(Invalid):
            check_sector(0,1,cert)


if __name__ == "__main__":
    unittest.main()
