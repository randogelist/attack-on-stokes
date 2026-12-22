import ArtinRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH07 (A : ArtinOrderFamily) : Prop :=
  Nonempty A.Object ∧ FINITE_IMAGE_ARTIN_RH A

/-- Backward-compatible original endpoint name. -/
abbrev RH07 := CX_RH07

#check CX_RH07

end TheEndOfRH.LiteratureRH
