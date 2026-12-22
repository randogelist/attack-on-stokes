import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

/-- A literal Selberg-class admission predicate and normalized meromorphic
completion must be supplied by a separate adapter. This is its zero-line
receiving endpoint, not a classification of the Selberg class. -/
def CX_RH20 (F : CompletedFamily) : Prop := F.UnitaryRH

/-- Backward-compatible original endpoint name. -/
abbrev RH20 := CX_RH20

#check CX_RH20

end TheEndOfRH.LiteratureRH
