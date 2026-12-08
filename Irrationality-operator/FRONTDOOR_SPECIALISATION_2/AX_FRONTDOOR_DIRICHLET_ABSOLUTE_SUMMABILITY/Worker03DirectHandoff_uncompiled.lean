import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Contract_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.supplication_03.ParentDigitSummability_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.supplication_03.DirichletShiftExpansion_uncompiled
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Independent direct AX04 receiver, using the exact uniform L-value bound
already in the AX03 native work-pass import closure at ee64c01a0bf9.
Unlike the worker-01 and worker-02 sub-axiom routes, this proof does not
import the AX04 conditional subspine or its cubic/inner implementations.
Parent digit convergence and exact digit norm identity are reused from the
isolated AX04 digit provider. All owner files remain untouched.
New assembly: native work check pending. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax04_worker03_outer_norm_summable (b : ℕ) (σ : ℝ)
    (hb : 2 ≤ b) (c : FrontdoorCode b σ) (i : DirichletLIndex) :
    Summable (fun j : ℕ => ‖dirichletLTerm b σ c i j‖) := by
  have hm := (ax04_digitSeries_summable b σ hb c).mul_left dirichletLBound
  refine hm.of_norm_bounded ?_
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ax04_term_norm_eq]
  calc
    _ ≤ NumberTheory.Frontdoor.variableTerm b c.val j * dirichletLBound :=
      mul_le_mul_of_nonneg_left (ax03_value_uniform_bound i (j + 1))
        (NumberTheory.Frontdoor.variableTerm_nonneg b c.val j)
    _ = _ := mul_comm _ _

/-- Exact frozen AX04 contract, assembled directly without local sub-axioms. -/
theorem ax04_worker03_native : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY where
  uniform_bound := ax03_value_uniform_bound
  normSummable := by
    intro b σ hb _ _ c i
    exact ax04_worker03_outer_norm_summable b σ hb c i
  summable := by
    intro b σ hb _ _ c i
    exact (ax04_worker03_outer_norm_summable b σ hb c i).of_norm

#print axioms ax04_worker03_native

end NumberTheory.FrontdoorSpecialisation2
