import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH.Descent

open LanglandsAssembly

variable {U : UniversalCompletedLFamily}

theorem URH_to_CX_RH08 {A : ArtinHolomorphyData}
    (P : ArtinRegularitySupply U A) (hu : UNIVERSAL_RH U) : CX_RH08 A := by
  classical
  refine ⟨P.nontrivial, ?_⟩
  intro L hL
  refine ⟨P.value L, ?_, P.agreement L hL⟩
  intro s
  by_cases hs : InCriticalStrip s
  · by_contra hb
    obtain ⟨M, hM⟩ := P.badPointCover L hL s hs hb
    exact hb (P.lineRegular L hL s (hu M s hM))
  · exact P.offStripRegular L hL s hs

#check URH_to_CX_RH08

end TheEndOfRH.LiteratureRH.Descent
