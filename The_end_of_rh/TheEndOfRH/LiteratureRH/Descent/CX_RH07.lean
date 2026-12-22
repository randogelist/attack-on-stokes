import TheEndOfRH.LiteratureRH.Descent.CX_RH06

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH07 {H : StripLFamily} {A : ArtinOrderFamily}
    (C : StripCover U H) (B : BrauerOrderSupply H A)
    (hA : Nonempty A.Object) (hu : UNIVERSAL_RH U) : CX_RH07 A :=
  ⟨hA, FINITE_HECKE_TO_ARTIN H A B (URH_to_CX_RH06 C hu).2⟩

#check URH_to_CX_RH07

end TheEndOfRH.LiteratureRH.Descent
