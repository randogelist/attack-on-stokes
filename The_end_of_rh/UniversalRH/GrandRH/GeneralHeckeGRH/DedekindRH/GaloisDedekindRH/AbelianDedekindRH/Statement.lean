import TheEndOfRH.Endpoints.GaloisDedekindRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Finite Galois over Q, with commutative automorphism group. -/
def AbelianOverQ (K : Type) [Field K] [NumberField K] : Prop :=
  IsGalois ℚ K ∧ ∀ a b : K ≃ₐ[ℚ] K, a * b = b * a

/-- Restriction to every finite abelian number field over Q. -/
def ABELIAN_DEDEKIND_RH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    AbelianOverQ K → DedekindFieldRH K

end TheEndOfRH
