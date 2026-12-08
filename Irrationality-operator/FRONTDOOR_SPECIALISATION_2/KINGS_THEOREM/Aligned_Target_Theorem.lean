import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.ALIGNED_SUB_PACKAGE_MAIN

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem KINGS_THEOREM_ALIGNED
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hParent : KX07Parent)
    (hAdmission : CoarseCodeAdmission)
    (hSum : FullRangeSummability)
    (hLeading : DirichletShiftLeadingCoefficient)
    (hExtract : RelativeBandExtraction)
    (hIso : KX03IsolationBridge)
    (hCount : KX04CountabilityBridge)
    (hTrdeg : TrdegTransfer K) :
    KINGS_THEOREM_TARGET K :=
  KINGS_THEOREM_ALIGNED_CONDITIONAL_CLOSURE K hParent hAdmission hSum
    hLeading hExtract hIso hCount hTrdeg

end NumberTheory.FrontdoorSpecialisation2.Kings
