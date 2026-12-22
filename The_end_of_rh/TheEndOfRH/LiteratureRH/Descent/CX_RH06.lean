import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH06 {H : StripLFamily} (C : StripCover U H)
    (hu : UNIVERSAL_RH U) : CX_RH06 H :=
  ⟨C.inhabited, restrictRH C.cover hu⟩

/-- Signed-order Artin RH via the existing Brauer factorization supply.
No inference from zero location to global holomorphy is made. -/

#check URH_to_CX_RH06

end TheEndOfRH.LiteratureRH.Descent
