import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH15 (F : CompletedFamily) : Prop := F.UnitaryRH

/-- Backward-compatible original endpoint name. -/
abbrev RH15 := CX_RH15

#check CX_RH15

end TheEndOfRH.LiteratureRH
