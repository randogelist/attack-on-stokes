import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH17 (F : CompletedFamily) : Prop := F.UnitaryRH

/-- Backward-compatible original endpoint name. -/
abbrev RH17 := CX_RH17

#check CX_RH17

end TheEndOfRH.LiteratureRH
