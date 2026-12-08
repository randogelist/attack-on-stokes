import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.supplication_01.TrdegLower_uncompiled
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Prepared theorem-backed provider; native elaboration is pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Lift the independent L-family into the generated intermediate field and
apply Mathlib's algebraically-independent cardinal lower bound. -/
theorem kx06_lower_candidate (K : Type*) [Field K] [Algebra K ℂ] :
    IndependentFamilyLowerBound K := by
  intro b σ c hAI
  let F := generatedField K b σ c
  let f : DirichletLIndex → F := fun i =>
    ⟨dirichletLSeries b σ c i,
      IntermediateField.subset_adjoin K _ ⟨some i, rfl⟩⟩
  have hf : AlgebraicIndependent K f := by
    apply AlgebraicIndependent.of_comp F.val
    change AlgebraicIndependent K (dirichletLSeries b σ c)
    exact hAI
  exact hf.cardinalMk_le_trdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
