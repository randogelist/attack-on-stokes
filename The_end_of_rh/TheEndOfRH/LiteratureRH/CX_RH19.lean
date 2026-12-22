import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH19 (F : CompletedFamily) : Prop := F.ZeroLine

/-- Backward-compatible original endpoint name. -/
abbrev RH19 := CX_RH19

#check CX_RH19

end TheEndOfRH.LiteratureRH
