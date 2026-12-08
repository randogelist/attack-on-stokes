import FRONTDOOR_SPECIALISATION_2.AX_COUNTABLE_RELATION_EXCLUSION.subspine.Core_uncompiled

/-! Explicit local sub-axiom propositions for the conditional AX07 spine.
These are theorem arguments, not global axioms. Their exact proof
providers are retained in the numbered supplications. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

/-- SUBAX01: the augmented nonzero finite relation index is countable. -/
def AX07_SUBAX_01 (K : Type*) [Field K] : Prop :=
  Countable (AX07NonzeroRelation K)

/-- SUBAX02: the union of finite zero fibres is countable, given SUBAX01. -/
def AX07_SUBAX_02 (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  ∀ b σ, AX07_SUBAX_01 K →
    DirichletFiniteRelationFibers b σ K →
      Set.Countable (ax07BadSet b σ K)

/-- SUBAX03: the complement of the bad set is exactly the independence locus. -/
def AX07_SUBAX_03 (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  ∀ b σ (c : FrontdoorCode b σ),
    c ∈ (ax07BadSet b σ K)ᶜ ↔
      LinearIndependent K (dirichletLWithOne b σ c)

end NumberTheory.FrontdoorSpecialisation2
