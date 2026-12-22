import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH18 {F : LanglandsFamily}
    (C : ZeroCover (grandMarked F) U) (hne : Nonempty F.Datum)
    (hu : UNIVERSAL_RH U) : CX_RH18 F :=
  ⟨hne, restrictRH C hu⟩

#check URH_to_CX_RH18

end TheEndOfRH.LiteratureRH.Descent
