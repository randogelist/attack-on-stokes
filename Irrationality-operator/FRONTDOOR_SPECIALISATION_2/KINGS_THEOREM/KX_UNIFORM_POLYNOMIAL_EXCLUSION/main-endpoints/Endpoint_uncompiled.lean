import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_02.UniformExclusion_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

abbrev KX05 (K : Type*) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  UniformAlgebraicIndependence K

theorem kx05_of_nodes (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (h₁ : KX01) (h₄ : KX04) : KX05 K :=
  kx05_exclusion_from_fibers K h₁.admission h₄

end NumberTheory.FrontdoorSpecialisation2.Kings
