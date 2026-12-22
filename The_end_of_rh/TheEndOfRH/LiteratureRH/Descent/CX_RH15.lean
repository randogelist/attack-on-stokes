import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH15 {F : CompletedFamily} (C : UnitaryCover U F)
    (hu : UNIVERSAL_RH U) : CX_RH15 F :=
  coveredCompleted_unitary C hu

#check URH_to_CX_RH15

end TheEndOfRH.LiteratureRH.Descent
