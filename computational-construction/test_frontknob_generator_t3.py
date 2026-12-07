"""Prepared controls for ADAPTIVE_GENERATOR_V1. Not executed."""
import unittest
from fractions import Fraction as F
from frontknob_rational_t3 import state
from frontknob_adaptive_t3 import check_sector
from frontknob_generator_t3 import (
    Budget, Plan, WorkExhausted, sqrt_up, ceil_dyadic, round_dyadic,
    imex_step, bernstein_r2, generate_candidate,
)


class GeneratorControls(unittest.TestCase):
    def test_exact_bounds(self):
        self.assertEqual(sqrt_up(F(2),3),F(3,2))
        self.assertEqual(sqrt_up(F(9,16),2),F(3,4))
        self.assertEqual(ceil_dyadic(F(1,3),3),F(3,8))
        self.assertEqual(round_dyadic(F(-1,3),3),F(-3,8))

    def test_shear_imex(self):
        a = state([[1,0,0,0,0,1,0,0,0]])
        # Exact diffusion-only step, with chosen coefficient rounding.
        b = imex_step(a,F(1),1,8,Budget(100))
        self.assertEqual(b,state([[1,0,0,0,0,"1/2",0,0,0]]))
        # Affine interpolation is not the exact heat solution:
        # its full residual has a nonzero verified upper bound.
        self.assertGreater(bernstein_r2(a,b,F(1),Budget(1000)),0)

    def test_small_sector_generated(self):
        plan = Plan(0,0,0,1,1,0,12,1,0,100)
        cert,out = generate_candidate(0,F(1,256),plan)
        self.assertEqual(out["tube_leaves"],1)
        self.assertEqual(cert["nodes"][0]["blocks"],[])
        self.assertEqual(check_sector(0,"1/256",cert),out)

    def test_budget_not_rejection(self):
        plan = Plan(0,0,0,1,1,0,12,1,0,1)
        with self.assertRaises(WorkExhausted):
            generate_candidate(0,F(1,256),plan)


if __name__ == "__main__":
    unittest.main()
