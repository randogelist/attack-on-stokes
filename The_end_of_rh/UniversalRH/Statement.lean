import LanglandsAssembly.UniversalGrandRHBridge

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Exact project Universal RH predicate, for the same fixed U as Master. -/
abbrev UNIVERSAL_RH (U : UniversalCompletedLFamily) : Prop :=
  UNIVERSAL_RH_PLUS U

end TheEndOfRH
