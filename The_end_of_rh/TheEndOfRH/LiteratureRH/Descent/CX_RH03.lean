import TheEndOfRH.LiteratureRH.Descent.CX_RH05

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH03 (C : DedekindCover U)
    (hu : UNIVERSAL_RH U) : CX_RH03 :=
  RH03_of_RH05 (URH_to_CX_RH05 C hu)

#check URH_to_CX_RH03

end TheEndOfRH.LiteratureRH.Descent
