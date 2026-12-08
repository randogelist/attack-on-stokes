import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Countably infinite index cardinality; use the modulus-one character and all weights. -/
def DirichletIndexCardinality : Prop :=
  Cardinal.mk DirichletLIndex = Cardinal.aleph0

/-- Transport the independent L-subfamily to the actual generated intermediate field. -/
def IndependentFamilyLowerBound (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  ∀ (b : ℕ) (σ : ℝ) (c : FrontdoorCode b σ),
    AlgebraicIndependent K (dirichletLSeries b σ c) →
      Cardinal.mk DirichletLIndex ≤ Algebra.trdeg K (↥(generatedField K b σ c))

end NumberTheory.FrontdoorSpecialisation2.Kings
