import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- KX06 is independent of the analytic KX02–KX05 construction. -/
abbrev KX06 (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  TrdegTransfer K

end NumberTheory.FrontdoorSpecialisation2.Kings
