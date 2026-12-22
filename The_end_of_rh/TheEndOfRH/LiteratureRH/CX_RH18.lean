import GrandRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH18 (F : LanglandsFamily) : Prop :=
  Nonempty F.Datum ∧ GRAND_RH F

/-- Backward-compatible original endpoint name. -/
abbrev RH18 := CX_RH18

#check CX_RH18

end TheEndOfRH.LiteratureRH
