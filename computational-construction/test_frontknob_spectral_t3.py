"""Analytical controls for SPECTRAL_SOLENOIDAL_V1. Not executed."""
import unittest
from fractions import Fraction as F
from pathlib import Path

from frontknob_rational_t3 import state, norm2, decode_json, Invalid
from frontknob_dissipative_t3 import signed_rate
from frontknob_spectral_t3 import (
    commutator_bound, inner, shell_basis, linear_image,
    psd, certify_bound, block_rate, check_sector, check_tube,
)


class SpectralControls(unittest.TestCase):
    def test_exact_psd(self):
        self.assertTrue(psd([[1,1],[1,1]]))
        self.assertTrue(psd([[0,0],[0,2]]))
        self.assertFalse(psd([[0,1],[1,1]]))
        self.assertFalse(psd([[1,2],[2,1]]))

    def test_orthogonal_metric(self):
        basis = shell_basis(0,1)
        self.assertEqual(len(basis),52)
        self.assertTrue(all(norm2(f,3)>0 for f in basis))
        for i,f in enumerate(basis):
            for j,g in enumerate(basis):
                self.assertEqual(inner(f,g),norm2(f,3) if i==j else 0)

    def test_zero_reference_full_rate(self):
        for method in ("uniform","schur"):
            self.assertTrue(certify_bound({},F(1,2),F(-1,2),method,1))
            self.assertFalse(certify_bound({},F(1,2),F(-51,100),method,1))
        self.assertFalse(certify_bound({},F(1,2),F(-2),"uniform",1))

    def test_small_shear_rate(self):
        v = state([[1,0,0,0,0,"1/200",0,0,0]])
        self.assertEqual(norm2(v,3),F(1,2500))
        self.assertEqual(commutator_bound(v),F(1,5))
        spec = {"method":"commutator","theta":"1/2","lambda":"-3/10"}
        c = block_rate(F(1,50),F(1,1000),[v],spec)
        self.assertEqual(c,F(-87,125))
        self.assertGreater(signed_rate(104*(F(2,50)+F(1,1000))),0)
        # This is only a rate test, not a validated trajectory.

    def test_linear_support(self):
        v = state([[1,0,0,0,0,"1/200",0,0,0]])
        f = state([[0,1,0,1,0,0,0,0,0]])
        image = linear_image(v,f,F(1,2))
        self.assertTrue(all(max(abs(j) for j in k)<=2 for k in image))

    def test_checked_tail_fixture(self):
        path = Path(__file__).parent/"fixtures"/"spectral_small_sector.json"
        cert = decode_json(path.read_bytes())
        out = check_sector(0,"1/100",cert)
        self.assertEqual(out["max_terminal_time"],"8")
        T,_,e = check_tube(0,1,{},F(1,140),cert["nodes"][0]["blocks"])
        self.assertEqual(T,8)
        self.assertEqual(e,F(3,868))
        cert["nodes"][0]["blocks"][0]["spectral"]["lambda"]="-51/100"
        with self.assertRaises(Invalid):
            check_sector(0,"1/100",cert)


if __name__=="__main__":
    unittest.main()
