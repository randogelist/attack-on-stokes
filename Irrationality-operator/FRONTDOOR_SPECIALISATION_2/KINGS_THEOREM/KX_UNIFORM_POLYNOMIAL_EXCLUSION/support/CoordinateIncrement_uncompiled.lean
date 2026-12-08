import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.RelativeTailProvider
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_03.DirichletShiftExpansion_uncompiled
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Independent KX05-owned cross-inference support for KX03.
Prepared source; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor

/-- The uniform coordinate bound follows from the singleton AX06 signed
series and the existing full-family tail estimate. It is independent of
the polynomial and holds for every coordinate simultaneously. -/
theorem kx05_support_coordinate_increment
    (hSum : FullRangeSummability) {b : ℕ} (hb : 2 ≤ b)
    (c d : FullCode b) (j : ℕ) (hdiff : firstDifference j c d)
    (i : DirichletLIndex) :
    ‖dirichletLSeries b 1 d i - dirichletLSeries b 1 c i‖ ≤
      (7/6 : ℝ) * dirichletLBound * digitScale j c d := by
  classical
  let g : DirichletLIndex →₀ ℂ := Finsupp.single i 1
  have hg (r : ℕ) : relationShift g r = dirichletLValue i r := by
    simp [g, relationShift, Finsupp.sum_single_index]
  have hdelta : linearDelta g c d =
      dirichletLSeries b 1 d i - dirichletLSeries b 1 c i := by
    simp [g, linearDelta, Finsupp.sum_single_index]
  have hB : 0 ≤ dirichletLBound :=
    (norm_nonneg (dirichletLValue i 0)).trans (ax03_value_uniform_bound i 0)
  have hfirst : ‖ax06SubspineTerm g c d j‖ ≤
      digitScale j c d * dirichletLBound := by
    rw [kx03_first_norm_eq, hg]
    exact mul_le_mul_of_nonneg_left (ax03_value_uniform_bound i (j+1))
      (kx03_digitScale_nonneg c d j)
  have htail0 := kx03_tail_le_of_shift_upper hb g c d j dirichletLBound hB
    (fun n _ => by rw [hg]; exact ax03_value_uniform_bound i (n+1))
  have hscale : 1 / (6 * (denom b (j+1) : ℝ)) ≤ digitScale j c d / 6 := by
    calc
      _ = (1 / (denom b (j+1) : ℝ)) / 6 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (kx03_digitScale_ge_inv_denom c d j hdiff.2) (by norm_num)
  have htail := htail0.trans (mul_le_mul_of_nonneg_left hscale hB)
  have hsplit := kx03_signed_split (hSum b 1 hb (by norm_num) le_rfl)
    g c d j hdiff.1
  calc
    ‖dirichletLSeries b 1 d i - dirichletLSeries b 1 c i‖ =
        ‖linearDelta g c d‖ := by rw [hdelta]
    _ ≤ ‖ax06SubspineTerm g c d j‖ + ‖ax06SubspineTail g c d j‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ digitScale j c d * dirichletLBound +
        dirichletLBound * (digitScale j c d / 6) := add_le_add hfirst htail
    _ = _ := by ring

end NumberTheory.FrontdoorSpecialisation2.Kings
