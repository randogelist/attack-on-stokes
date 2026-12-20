import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.main
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Coarse scalar estimates for a two-term trial
Using the same Euler constant in the first coefficient and the total mass
keeps the required bounds small. -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

private theorem log_two_pi_lt : Real.log (2 * Real.pi) < 46 / 25 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have he : (6284 : ℝ) / 1000 < Real.exp (46 / 25) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  exact lt_trans (by linarith only [Real.pi_lt_d4]) he

private theorem gamma_gt : 14 / 25 < Real.eulerMascheroniConstant := by
  have he : Real.eulerMascheroniSeq 31 =
      290774257297357 / 72201776446800 - 5 * Real.log 2 := by
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
      norm_num
    norm_num [Real.eulerMascheroniSeq, h32]
  refine lt_trans ?_ (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31)
  rw [he]
  linarith only [Real.log_two_lt_d9]

theorem trial_four_margin :
    1/25 + ((4/5)*(1-Real.eulerMascheroniConstant)-1/5)^2 +
      (32/25)*(exactMass-1-(1-Real.eulerMascheroniConstant)^2) +
      (2/25)*(exactMass-1) < 3064 / 15625 := by
  unfold exactMass
  nlinarith only [gamma_gt, log_two_pi_lt,
    sq_nonneg (Real.eulerMascheroniConstant - 14/25)]

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
