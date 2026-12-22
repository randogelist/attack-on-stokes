import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH07
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH07. No other literature endpoint is a premise. -/
def Gap : Prop :=
  Nonempty selectedFamilies.artin.Object ∧
    (∀ L s, InCriticalStrip s → selectedFamilies.artin.signedOrder L s ≠ 0 →
      ∃ M : selectedUniversal.Object, selectedUniversal.nontrivialZero M s)

/-- A Brauer packet supplies support through the canonical finite inclusion.
No assertion about the existence of an arbitrary finite Hecke object is needed. -/
theorem of_brauer
    (B : BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin)
    (w : Nonempty selectedFamilies.artin.Object) : Gap := by
  classical
  refine ⟨w, ?_⟩
  intro L s hs hn
  by_contra h
  apply hn
  rw [B.signed_identity L s hs]
  apply Finset.sum_eq_zero
  intro i _
  have ho : B.heckeOrder (B.factor L i) s = 0 := by
    by_contra hne
    exact h (canonicalFiniteHeckeCover literalDirichletFamily selectedFamilies
      (B.factor L i) s (show InCriticalStrip s ∧
        selectedFamilies.finiteHecke.value (B.factor L i) s = 0 from
          ⟨hs,B.order_readout (B.factor L i) s hs hne⟩))
  rw [ho, mul_zero]

theorem descend (hu : UNIVERSAL_RH selectedUniversal) (h : Gap) :
    CX_RH07 selectedFamilies.artin :=
  by
    refine ⟨h.1, ?_⟩
    intro L s hs hn
    obtain ⟨M,hM⟩ := h.2 L s hs hn
    exact hu M s hM

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH07
