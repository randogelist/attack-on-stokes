import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_03.CoordinateDisplacementProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_04.PolynomialQuadraticProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_04.DigitGrowth_uncompiled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scoped KX03 Taylor construction. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

/-- The actual quadratic remainder is absorbed at the same scale used
in RelativeLinearSeparation. The parent maximal-digit growth is the
only further input, with no Taylor hypothesis remaining. -/
theorem kx03_taylor_small_from_growth (hSum : FullRangeSummability)
    (hGrowth : MaximalDigitGrowth) : PolynomialTaylorSmall := by
  intro b hb P c N hN a ha
  have hM : 0 ≤ 2 * dirichletLBound :=
    mul_nonneg (by norm_num) kx03_LBound_nonneg
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    kx03_polynomial_quadratic_bound c (2*dirichletLBound) hM
      (fun j d hd i => kx03_coordinate_displacement hSum hb c d j hd i) P
  let ε : ℝ := min 1 (a/(B+1))
  have hB1 : 0 < B+1 := by linarith
  have hε : 0 < ε := lt_min (by norm_num) (div_pos ha hB1)
  obtain ⟨J, hJ⟩ := hGrowth b N hb hN ε hε
  refine ⟨J, ?_⟩
  intro j d hj hdiff
  let s := digitScale j c d
  let p : ℝ := (N : ℝ)^(2*(j+1))
  have hNreal : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < p := pow_pos (by linarith : 0 < (N:ℝ)) _
  have hp1 : 1 ≤ p := by
    simpa only [p, one_pow] using
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hNreal (2*(j+1)))
  have hspos : 0 < s :=
    (div_pos zero_lt_one (denom_cast_positive b (j+1))).trans_le
      (kx03_digitScale_ge_inv_denom c d j hdiff.2)
  have hsp : s*p < ε := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (kx03_digitScale_le_maximal c d j) hp.le)
    exact hJ j hj
  have hs_sp : s ≤ s*p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1 hspos.le
  have hs1 : s ≤ 1 := hs_sp.trans
    ((le_of_lt hsp).trans (min_le_left _ _))
  have hsmall : s*p < a/(B+1) := hsp.trans_le (min_le_right _ _)
  have hprod := (lt_div_iff₀ hB1).1 hsmall
  have hBsp : B*(s*p) < a := by
    have hnonneg : 0 ≤ s*p := mul_nonneg hspos.le hp.le
    nlinarith only [hprod, hnonneg]
  have hR : ‖kx03_polyRemainder P c d‖ ≤ B*s^2 :=
    (hbound j d hdiff hs1).2
  change ‖kx03_polyRemainder P c d‖ < a*s/p
  calc
    _ ≤ B*s^2 := hR
    _ < a*s/p := (lt_div_iff₀ hp).2 (calc
      B*s^2*p = (B*(s*p))*s := by ring
      _ < a*s := mul_lt_mul_of_pos_right hBsp hspos)

end NumberTheory.FrontdoorSpecialisation2.Kings
