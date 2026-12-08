import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_02.UniformDirichletBound_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_03.ParentDigitSummability_uncompiled
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Initial AX04 construction: compare the outer norms with a constant
multiple of the native summable FRONTDOOR digit sequence. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_outer_term_bound (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) (j : ℕ) :
    ‖dirichletLTerm b σ c i j‖ ≤
      dirichletLBound * NumberTheory.Frontdoor.variableTerm b c.val j := by
  rw [ax04_term_norm_eq, mul_comm dirichletLBound]
  exact mul_le_mul_of_nonneg_left (ax04_uniform_bound i (j + 1))
    (NumberTheory.Frontdoor.variableTerm_nonneg b c.val j)

theorem ax04_outer_norm_summable (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (c : FrontdoorCode b σ) (i : DirichletLIndex) :
    Summable (fun j : ℕ => ‖dirichletLTerm b σ c i j‖) := by
  have hm := (ax04_digitSeries_summable b σ hb c).mul_left dirichletLBound
  refine hm.of_norm_bounded ?_
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ax04_outer_term_bound b σ c i j

theorem ax04_outer_summable (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) :
    DirichletLSeriesSummable b σ := by
  intro c i
  exact (ax04_outer_norm_summable b σ hb c i).of_norm

end NumberTheory.FrontdoorSpecialisation2
