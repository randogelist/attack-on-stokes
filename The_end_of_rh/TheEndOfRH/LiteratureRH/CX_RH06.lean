import FiniteHeckeGRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH06 (H : StripLFamily) : Prop :=
  Nonempty H.Object ∧ FINITE_HECKE_GRH H

/-- Backward-compatible original endpoint name. -/
abbrev RH06 := CX_RH06

#check CX_RH06

end TheEndOfRH.LiteratureRH
