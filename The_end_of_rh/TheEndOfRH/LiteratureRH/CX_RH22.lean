import UniversalRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH22 (U : UniversalCompletedLFamily) : Prop :=
  Nonempty U.Object ∧ UNIVERSAL_RH U

/-- Backward-compatible original endpoint name. -/
abbrev RH22 := CX_RH22

#check CX_RH22

end TheEndOfRH.LiteratureRH
