import RiemannHypothesis.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

/-! Independent receiving interface; compilation does not establish RH. -/

abbrev CX_RH01 : Prop := CLASSICAL_RH

/-- Backward-compatible original endpoint name. -/
abbrev RH01 := CX_RH01

#check CX_RH01

end TheEndOfRH.LiteratureRH
