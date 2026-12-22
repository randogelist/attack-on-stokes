import TheEndOfRH.LiteratureRH.Descent.ArtinProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinCarriers
open CanonicalProviders ProviderRH08 ProviderRH07Euler

variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

def Varies (A : ArtinHolomorphyData) : Prop :=
  ∃ L, A.irreducibleNontrivial L ∧ ∃ s : ℂ, 1 < s.re ∧ A.eulerValue L s ≠ 1

theorem finiteWitness (D : Realization F A B) (E : Euler F.finiteHecke B)
    (v : Varies A) : Nonempty F.finiteHecke.Object := by
  obtain ⟨L, hL, s, hs, hn⟩ := v
  let b := D.readout.embed (D.index L)
  by_contra hempty
  have he : (∏ i : Fin (E.count b),
      (F.finiteHecke.value (E.factors b i)) ^ (E.exponent b i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact (hempty ⟨E.factors b i⟩).elim
  apply hn
  exact (D.euler L hL s hs).2.symm.trans ((E.agreement b s hs).trans
    (congrFun he s))

theorem joint (D : Realization F A B) (E : Euler F.finiteHecke B)
    (v : Varies A) (h : ArtinCancellation.Effective D E)
    (hu : UNIVERSAL_RH (root F)) :
    CX_RH06 F.finiteHecke ∧ CX_RH07 F.artin ∧ CX_RH08 A := by
  have pair := ArtinProviders.endpoints D E h
  exact ⟨URH_to_CX_RH06 ((finite_iff F).2 (finiteWitness D E v)) hu, pair.2 hu, pair.1⟩

#print axioms finiteWitness
#print axioms joint
end TheEndOfRH.LiteratureRH.Descent.ArtinCarriers
