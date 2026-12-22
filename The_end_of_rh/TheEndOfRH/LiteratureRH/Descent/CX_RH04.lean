import TheEndOfRH.LiteratureRH.Descent.CX_RH05

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH04 (C : DedekindCover U)
    (hu : UNIVERSAL_RH U) : CX_RH04 :=
  RH04_of_RH05 (URH_to_CX_RH05 C hu)

#check URH_to_CX_RH04

end TheEndOfRH.LiteratureRH.Descent
