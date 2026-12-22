import DedekindRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

abbrev CX_RH05 : Prop := ALL_FIELD_DEDEKIND_RH

/-- Backward-compatible original endpoint name. -/
abbrev RH05 := CX_RH05

#check CX_RH05

end TheEndOfRH.LiteratureRH
