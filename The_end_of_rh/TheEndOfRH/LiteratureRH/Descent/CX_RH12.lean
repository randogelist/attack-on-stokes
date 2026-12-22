import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH12 {F : SymmetricPowerFamily}
    (C : CompletedCover U F.completed) (hu : UNIVERSAL_RH U) : CX_RH12 F :=
  coveredCompleted_zeroLine C hu

#check URH_to_CX_RH12

end TheEndOfRH.LiteratureRH.Descent
