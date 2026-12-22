import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH06
open LanglandsAssembly CanonicalProviders

variable {F : RHFamilyData}

theorem finite_zero (B : BrauerOrderSupply F.finiteHecke F.artin)
    (L : F.artin.Object) (s : ℂ) (hs : InCriticalStrip s)
    (hn : F.artin.signedOrder L s ≠ 0) :
    ∃ T : F.finiteHecke.Object, F.finiteHecke.value T s = 0 := by
  classical
  by_contra h
  apply hn
  rw [B.signed_identity L s hs]
  apply Finset.sum_eq_zero
  intro i _
  have ho : B.heckeOrder (B.factor L i) s = 0 := by
    by_contra he
    exact h ⟨B.factor L i, B.order_readout (B.factor L i) s hs he⟩
  rw [ho, mul_zero]

theorem witnesses (B : BrauerOrderSupply F.finiteHecke F.artin)
    (P : FiniteHeckeDedekindProduct F.dedekind F.finiteHecke)
    (D : ZeroCover (dedekindMarked F.dedekind) F.hecke.marked)
    (HtoG : ZeroCover F.hecke.marked (grandMarked F.grand))
    (L : F.artin.Object) (s : ℂ) (hs : InCriticalStrip s)
    (hn : F.artin.signedOrder L s ≠ 0) :
    StripCover (root F) F.finiteHecke ∧ Nonempty F.artin.Object ∧
    StripCover (root F) F.hecke ∧ Nonempty F.grand.Datum := by
  obtain ⟨T, hz⟩ := finite_zero (F := F) B L s hs hn
  obtain ⟨i, hi⟩ := P.contains T
  have hd : P.dedekindValue (P.extension T) s = 0 := by
    rw [P.product_identity T s hs]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi]
    exact hz
  obtain ⟨H, hH⟩ := D (P.extension T) s
    (P.zero_readout _ s hs hd)
  obtain ⟨G, _⟩ := HtoG H s hH
  exact ⟨(finite_iff F).2 ⟨T⟩, ⟨L⟩, (general_iff F).2 ⟨H⟩, ⟨G⟩⟩

#print axioms finite_zero
#print axioms witnesses
end TheEndOfRH.LiteratureRH.Descent.ProviderRH06
