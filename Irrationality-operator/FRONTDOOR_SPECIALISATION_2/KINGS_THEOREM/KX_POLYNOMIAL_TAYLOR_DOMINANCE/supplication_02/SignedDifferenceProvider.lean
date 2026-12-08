import Frontdoor.VariableTailEdge
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.RelativeLinearEndpoint
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_01.Worker02SignedExpansion_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_03.Worker02LateDominance_uncompiled

/-! Scoped KX03 relative dominance. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

/-- Reuse the actual AX06 affine difference rather than reconstructing
the signed series from scratch. -/
theorem kx03_linearDelta_eq_affine {b : ℕ} (g : DirichletLIndex →₀ ℂ)
    (c d : FullCode b) :
    linearDelta g c d =
      dirichletAffineValue b 1 g d - dirichletAffineValue b 1 g c := by
  classical
  unfold linearDelta dirichletAffineValue Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem kx03_signed_split {b : ℕ} (hs : DirichletLSeriesSummable b 1)
    (g : DirichletLIndex →₀ ℂ) (c d : FullCode b) (j : ℕ)
    (hpre : prefixAgree j c d) :
    linearDelta g c d =
      ax06SubspineTerm g c d j + ax06SubspineTail g c d j := by
  rw [kx03_linearDelta_eq_affine]
  exact ax06_worker02_signed_split hs g c d j hpre

theorem kx03_digitScale_nonneg {b : ℕ} (c d : FullCode b) (j : ℕ) :
    0 ≤ digitScale j c d :=
  div_nonneg (abs_nonneg _) (denom_cast_positive b (j+1)).le

theorem kx03_digitScale_ge_inv_denom {b : ℕ} (c d : FullCode b) (j : ℕ)
    (hne : c.val j ≠ d.val j) :
    1 / (denom b (j+1) : ℝ) ≤ digitScale j c d := by
  exact div_le_div_of_nonneg_right
    (ax06_worker02_signedDigit_abs_ge_one c d j hne)
    (denom_cast_positive b (j+1)).le

theorem kx03_digitScale_le_maximal {b : ℕ} (c d : FullCode b) (j : ℕ) :
    digitScale j c d ≤ variableTerm b (alphabet b 1) j := by
  exact div_le_div_of_nonneg_right
    (ax06_worker02_signedDigit_abs_le c d j)
    (denom_cast_positive b (j+1)).le

theorem kx03_first_norm_eq {b : ℕ} (g : DirichletLIndex →₀ ℂ)
    (c d : FullCode b) (j : ℕ) :
    ‖ax06SubspineTerm g c d j‖ =
      digitScale j c d * ‖relationShift g (j+1)‖ :=
  ax06_worker02_differenceTerm_norm g c d j

end NumberTheory.FrontdoorSpecialisation2.Kings
