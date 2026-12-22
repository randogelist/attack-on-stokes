import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH22 (hne : Nonempty U.Object)
    (hu : UNIVERSAL_RH U) : CX_RH22 U :=
  ⟨hne, hu⟩

#check URH_to_CX_RH22

end TheEndOfRH.LiteratureRH.Descent
