import DirichletGRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

abbrev CX_RH02 : Prop := DIRICHLET_GRH

/-- Backward-compatible original endpoint name. -/
abbrev RH02 := CX_RH02

#check CX_RH02

end TheEndOfRH.LiteratureRH
