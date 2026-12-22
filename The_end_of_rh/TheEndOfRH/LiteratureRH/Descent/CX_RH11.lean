import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH11 (C : EllipticCover U)
    (hu : UNIVERSAL_RH U) : CX_RH11 := by
  intro E hE
  refine ⟨C.existsCompletion E hE, ?_⟩
  intro L Λ hC s hz
  obtain ⟨M, hM⟩ := C.cover E hE L Λ hC s hz
  have h := hu M (s - ((1 / 2 : ℝ) : ℂ)) hM
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  linarith

#check URH_to_CX_RH11

end TheEndOfRH.LiteratureRH.Descent
