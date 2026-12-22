import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH13 {F : CompletedFamily} (C : CompletedCover U F)
    (hw : ∀ L, F.weight L = 1) (hu : UNIVERSAL_RH U) : CX_RH13 F :=
  ⟨hw, coveredCompleted_zeroLine C hu⟩

#check URH_to_CX_RH13

end TheEndOfRH.LiteratureRH.Descent
