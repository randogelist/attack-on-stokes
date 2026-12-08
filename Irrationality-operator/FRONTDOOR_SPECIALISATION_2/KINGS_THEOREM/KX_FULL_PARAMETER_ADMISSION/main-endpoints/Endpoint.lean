import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.COARSE.Conditions

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- The admission definition used by the detailed KX01 provider is exactly
the compiled coarse admission condition. -/
abbrev FullCodeAdmission : Prop := CoarseCodeAdmission

/-- KX01 public supply to the verified coarse capstone.
Quantitative digit bounds and growth stay in the detailed KX01 record. -/
structure KX01Endpoint : Prop where
  admission : CoarseCodeAdmission
  summability : FullRangeSummability

end NumberTheory.FrontdoorSpecialisation2.Kings
