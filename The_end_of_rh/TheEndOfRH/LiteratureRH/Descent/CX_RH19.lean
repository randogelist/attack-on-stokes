import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH19 {F : CompletedFamily} (C : CompletedCover U F)
    (hu : UNIVERSAL_RH U) : CX_RH19 F :=
  coveredCompleted_zeroLine C hu

#check URH_to_CX_RH19

end TheEndOfRH.LiteratureRH.Descent
