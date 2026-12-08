import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.Exclusion
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.Receiver

/-! Coarse conditional construction. All unresolved mathematics is explicit.
No native work pass is claimed by this source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- Coarse spine assembly: five explicit mathematical inputs, no dummy
assumption of KINGS_THEOREM_TARGET itself. -/
theorem KINGS_THEOREM_COARSE_CONDITIONAL_CLOSURE
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hParent : CoarseParentFrontdoor)
    (hAdmission : CoarseCodeAdmission)
    (hSum : FullRangeSummability)
    (hFull : CoarseFullCodeIndependence K)
    (hTrdeg : TrdegTransfer K) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_coarse_of_uniform K hParent hSum
    (coarse_kx05_uniform K hAdmission hFull) hTrdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
