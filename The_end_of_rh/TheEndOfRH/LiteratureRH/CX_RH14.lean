import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH14 (F : CompletedFamily) : Prop := F.ZeroLine

/-- Backward-compatible original endpoint name. -/
abbrev RH14 := CX_RH14

#check CX_RH14

end TheEndOfRH.LiteratureRH
