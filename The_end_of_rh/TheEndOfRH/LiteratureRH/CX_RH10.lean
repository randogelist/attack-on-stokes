import GeneralHeckeGRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH10 (H : StripLFamily) : Prop :=
  Nonempty H.Object ∧ GENERAL_HECKE_GRH H

/-- Backward-compatible original endpoint name. -/
abbrev RH10 := CX_RH10

#check CX_RH10

end TheEndOfRH.LiteratureRH
