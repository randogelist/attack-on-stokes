import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH21 {F : WeilFamily} (C : WeilSpectralCover U F)
    (hu : UNIVERSAL_RH U) : CX_RH21 F := by
  refine ⟨C.inhabited, ?_⟩
  intro L
  obtain ⟨M, z, hz, heq⟩ := C.cover L
  rw [heq, hu M z hz]
  rw [show ((F.degree L : ℝ) - 1) / 2 + (1 : ℝ) / 2 =
    (F.degree L : ℝ) / 2 by ring]

#check URH_to_CX_RH21

end TheEndOfRH.LiteratureRH.Descent
