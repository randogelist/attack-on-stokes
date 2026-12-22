import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH10 {H : StripLFamily} (C : StripCover U H)
    (hu : UNIVERSAL_RH U) : CX_RH10 H :=
  ⟨C.inhabited, restrictRH C.cover hu⟩

#check URH_to_CX_RH10

end TheEndOfRH.LiteratureRH.Descent
