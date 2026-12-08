import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.RelativeTailProvider
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_03.DirichletShiftExpansion_uncompiled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scoped KX03 Taylor construction. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

theorem kx03_LBound_nonneg : 0 ≤ dirichletLBound := by
  unfold dirichletLBound
  exact tsum_nonneg (fun _ => by positivity)

/-- At the first differing digit all coordinates move at most a fixed
multiple of the exact signed-digit scale. The full-family tail bound,
not the absolute displacement of either code, is essential. -/
theorem kx03_coordinate_displacement (hSum : FullRangeSummability)
    {b : ℕ} (hb : 2 ≤ b) (c d : FullCode b) (j : ℕ)
    (hdiff : firstDifference j c d) (i : DirichletLIndex) :
    ‖dirichletLSeries b 1 d i - dirichletLSeries b 1 c i‖ ≤
      (2 * dirichletLBound) * digitScale j c d := by
  classical
  let g : DirichletLIndex →₀ ℂ := Finsupp.single i 1
  let S := digitScale j c d
  let q : ℝ := (denom b (j+1) : ℝ)
  let D := dirichletLBound
  have hD : 0 ≤ D := kx03_LBound_nonneg
  have hq : 0 < q := denom_cast_positive b (j+1)
  have hS : 0 ≤ S := kx03_digitScale_nonneg c d j
  have hds : 1/q ≤ S := kx03_digitScale_ge_inv_denom c d j hdiff.2
  have hshift (r : ℕ) : relationShift g r = dirichletLValue i r := by
    simp [g, relationShift, Finsupp.sum_single_index]
  have hdelta : linearDelta g c d =
      dirichletLSeries b 1 d i - dirichletLSeries b 1 c i := by
    simp [g, linearDelta, Finsupp.sum_single_index]
  have hfirst : ‖ax06SubspineTerm g c d j‖ ≤ S * D := by
    rw [kx03_first_norm_eq, hshift]
    exact mul_le_mul_of_nonneg_left (ax03_value_uniform_bound i (j+1)) hS
  have htail0 := kx03_tail_le_of_shift_upper hb g c d j D hD
    (fun n _ => by rw [hshift]; exact ax03_value_uniform_bound i (n+1))
  have hsmall : 1 / (6*q) ≤ 1/q := by
    apply (div_le_div_iff₀ (by positivity : 0 < 6*q) hq).2
    linarith only [hq]
  have htail : ‖ax06SubspineTail g c d j‖ ≤ D * S := by
    exact htail0.trans (mul_le_mul_of_nonneg_left (hsmall.trans hds) hD)
  have hsplit := kx03_signed_split (hSum b 1 hb (by norm_num) le_rfl)
    g c d j hdiff.1
  calc
    ‖dirichletLSeries b 1 d i - dirichletLSeries b 1 c i‖ =
        ‖linearDelta g c d‖ := by rw [hdelta]
    _ ≤ ‖ax06SubspineTerm g c d j‖ + ‖ax06SubspineTail g c d j‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ S * D + D * S := add_le_add hfirst htail
    _ = (2 * dirichletLBound) * digitScale j c d := by
      dsimp [S, D]
      ring

end NumberTheory.FrontdoorSpecialisation2.Kings
