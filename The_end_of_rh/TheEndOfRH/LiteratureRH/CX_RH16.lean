import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH16 (F : CompletedFamily) : Prop := F.UnitaryRH

/-- Backward-compatible original endpoint name. -/
abbrev RH16 := CX_RH16

#check CX_RH16

end TheEndOfRH.LiteratureRH
