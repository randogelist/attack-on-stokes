import TheEndOfRH.LiteratureRH.Descent.ProviderRH07Euler
import TheEndOfRH.LiteratureRH.Descent.ProviderRH08

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinJoint
open CanonicalProviders ProviderRH08 ProviderRH07Euler

variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

def NoPoles (D : Realization F A B) : Prop :=
  ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ, InCriticalStrip s →
    0 ≤ F.artin.signedOrder (D.index L) s

theorem entire_iff (D : Realization F A B) : CX_RH08 A ↔ NoPoles D := by
  constructor
  · intro h L hL s hs
    obtain ⟨f, hf, he⟩ := h.2 L hL
    have ha : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
    have hm : MeromorphicOn f Set.univ := fun z hz => (ha z hz).meromorphicAt
    have hg := germs (D.globalMeromorphic L hL) hm
      (fun z hz => (D.euler L hL z hz).2.trans (he z hz).symm) s
    have ho := (ha s (Set.mem_univ s)).meromorphicOrderAt_nonneg
    rw [← meromorphicOrderAt_congr hg, ← D.readout.exact_order _ s hs,
      ← WithTop.coe_zero, WithTop.coe_le_coe] at ho
    exact ho
  · intro h
    refine ⟨D.witness, ?_⟩
    intro L hL
    have hm := D.globalMeromorphic L hL
    refine ⟨toMeromorphicNFOn (B.value (D.readout.embed (D.index L))) Set.univ, ?_, ?_⟩
    · intro s
      apply regular hm
      by_cases hs : InCriticalStrip s
      · rw [← D.readout.exact_order _ s hs, ← WithTop.coe_zero, WithTop.coe_le_coe]
        exact h L hL s hs
      · exact D.exterior L hL s hs
    · intro s hs
      exact (preserve hm s (D.euler L hL s hs).1).trans (D.euler L hL s hs).2

theorem line_iff (D : Realization F A B) (h7 : CX_RH07 F.artin) :
    CX_RH08 A ↔ Line D := by
  rw [entire_iff D]
  constructor
  · intro h L hL s hs
    apply h L hL s
    unfold InCriticalStrip
    rw [hs]
    norm_num
  · intro h L hL s hs
    by_cases hz : F.artin.signedOrder (D.index L) s = 0
    · exact le_of_eq hz.symm
    exact h L hL s (h7.2 _ s hs hz)

theorem joint (D : Realization F A B) (E : Euler F.finiteHecke B)
    (hu : UNIVERSAL_RH (root F)) : CX_RH07 F.artin ∧ (CX_RH08 A ↔ Line D) := by
  obtain ⟨L, _⟩ := D.witness
  have h := signed F E D.readout ⟨D.index L⟩ hu
  exact ⟨h, line_iff D h⟩

#print axioms entire_iff
#print axioms line_iff
#print axioms joint
end TheEndOfRH.LiteratureRH.Descent.ArtinJoint
