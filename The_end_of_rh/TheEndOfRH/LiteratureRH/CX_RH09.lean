import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

/-- Complete algebraic Weil-parameter zero location in unitary normalization.
The additional holomorphy claim may be supplied independently. -/
def CX_RH09 (F : CompletedFamily) : Prop := F.UnitaryRH

/-- Backward-compatible original endpoint name. -/
abbrev RH09 := CX_RH09

#check CX_RH09

end TheEndOfRH.LiteratureRH
