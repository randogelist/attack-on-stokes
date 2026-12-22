import DedekindRH.Statement
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

def CX_RH03 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    NumberField.IsTotallyReal K → DedekindFieldRH K

/-- Backward-compatible original endpoint name. -/
abbrev RH03 := CX_RH03

#check CX_RH03

end TheEndOfRH.LiteratureRH
