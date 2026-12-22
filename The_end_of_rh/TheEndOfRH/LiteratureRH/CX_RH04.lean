import DedekindRH.Statement
import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH04 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    NumberField.IsCMField K → DedekindFieldRH K

/-- Backward-compatible original endpoint name. -/
abbrev RH04 := CX_RH04

#check CX_RH04

end TheEndOfRH.LiteratureRH
