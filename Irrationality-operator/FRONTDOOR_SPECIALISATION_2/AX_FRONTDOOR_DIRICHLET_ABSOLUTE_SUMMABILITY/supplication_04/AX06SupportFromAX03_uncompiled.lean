import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Contract_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_03.DirichletShiftExpansion_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_03.ParentDigitSummability_uncompiled
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# AX04 support from the AX06 owner

Use AX03's already constructed inner uniform-bound theorem directly.
Do not import AX03's public/native assembly, AX04's original cubic or
inner comparison providers, or AX06. The only other local dependency is
AX04's existing parent digit-series and norm-identity supplication.

The exact AX04 contract is retained. The source of ax03_value_uniform_bound
was checked against the native AX03 work-pass revision; this new target
itself remains uncompiled.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- Pointwise outer comparison using the existing AX03 uniform bound. -/
theorem ax04_ax06support_outer_bound
    (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ)
    (i : DirichletLIndex) (j : ℕ) :
    ‖dirichletLTerm b σ c i j‖ ≤
      dirichletLBound * NumberTheory.Frontdoor.variableTerm b c.val j := by
  rw [ax04_term_norm_eq, mul_comm dirichletLBound]
  exact mul_le_mul_of_nonneg_left (ax03_value_uniform_bound i (j + 1))
    (NumberTheory.Frontdoor.variableTerm_nonneg b c.val j)

/-- Absolute convergence follows by comparison with the native digit series. -/
theorem ax04_ax06support_outer_norm_summable
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (c : FrontdoorCode b σ) (i : DirichletLIndex) :
    Summable (fun j : ℕ => ‖dirichletLTerm b σ c i j‖) := by
  have hm := (ax04_digitSeries_summable b σ hb c).mul_left dirichletLBound
  refine hm.of_norm_bounded ?_
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ax04_ax06support_outer_bound b σ c i j

/-- Exact AX04, with no explicit mathematical AX or sub-axiom hypotheses. -/
theorem ax04_ax06support_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY where
  uniform_bound := ax03_value_uniform_bound
  normSummable := by
    intro b σ hb _ _ c i
    exact ax04_ax06support_outer_norm_summable b σ hb c i
  summable := by
    intro b σ hb _ _ c i
    exact (ax04_ax06support_outer_norm_summable b σ hb c i).of_norm

end NumberTheory.FrontdoorSpecialisation2
