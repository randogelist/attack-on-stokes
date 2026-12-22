import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH13 (F : CompletedFamily) : Prop :=
  (∀ L, F.weight L = 1) ∧ F.ZeroLine

/-- Backward-compatible original endpoint name. -/
abbrev RH13 := CX_RH13

#check CX_RH13

end TheEndOfRH.LiteratureRH
