import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH05 (C : DedekindCover U)
    (hu : UNIVERSAL_RH U) : CX_RH05 := by
  intro K _ _
  refine ⟨C.existsContinuation K, ?_⟩
  intro f s hs hz
  obtain ⟨M, hM⟩ := C.zeroCover K f s hs hz
  exact hu M s hM

#check URH_to_CX_RH05

end TheEndOfRH.LiteratureRH.Descent
