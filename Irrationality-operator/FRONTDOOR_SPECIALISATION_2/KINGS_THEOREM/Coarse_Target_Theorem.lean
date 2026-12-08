import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.SUB_PACKAGE_MAIN

/-! Coarse conditional construction. All unresolved mathematics is explicit.
No native work pass is claimed by this source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- First conditional work-check target; the exact frozen conclusion is
unchanged. Fine-grained KX proofs are intentionally outside this import tree. -/
theorem KINGS_THEOREM_COARSE
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hParent : CoarseParentFrontdoor)
    (hAdmission : CoarseCodeAdmission)
    (hSum : FullRangeSummability)
    (hFull : CoarseFullCodeIndependence K)
    (hTrdeg : TrdegTransfer K) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_COARSE_CONDITIONAL_CLOSURE K hParent hAdmission hSum hFull hTrdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
