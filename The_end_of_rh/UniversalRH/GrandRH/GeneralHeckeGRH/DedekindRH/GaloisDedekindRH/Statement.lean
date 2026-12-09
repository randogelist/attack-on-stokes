import TheEndOfRH.Endpoints.DedekindRH.Statement
import Mathlib.FieldTheory.Galois.Basic

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Restriction to every finite Galois number field over Q. -/
def GALOIS_DEDEKIND_RH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    IsGalois ℚ K → DedekindFieldRH K

end TheEndOfRH
