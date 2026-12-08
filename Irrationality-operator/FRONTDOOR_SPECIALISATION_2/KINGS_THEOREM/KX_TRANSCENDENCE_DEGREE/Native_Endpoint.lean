import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.«main-endpoints».NativeProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_TRANSCENDENCE_DEGREE.CONDITIONAL_SUB_PACKAGE_MAIN

/-! KX06 exact public discharge candidate. All three cardinality conditions
are supplied by theorem terms. Native work evidence is required separately. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

/-- Local conditional assembly, retaining the exact KX06 public contract. -/
theorem kx06_conditional_of_bounds (K : Type*) [Field K] [Algebra K ℂ]
    (hIndex : DirichletIndexCardinality)
    (hLower : IndependentFamilyLowerBound K)
    (hUpper : GeneratedFieldUpperBound K) : KX06 K :=
  kx06_of_cardinal_bounds K hIndex hLower hUpper

/-- No additional research premises in the countable-field scope of KINGS.
The algebraic-independence antecedent is part of TrdegTransfer itself,
not an unresolved external obligation of this provider. -/
theorem kx06_native (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    KX06 K :=
  kx06_native_candidate K

end NumberTheory.FrontdoorSpecialisation2.Kings
