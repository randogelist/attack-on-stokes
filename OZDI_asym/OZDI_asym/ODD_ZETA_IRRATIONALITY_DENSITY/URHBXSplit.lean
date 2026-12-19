import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrincipalSpine

/-! BX-01, steps 1–3. Preserve the location of each marked zero when
compressing the selected tagged family to its three remaining sectors. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

/-- A zero of a finite Hecke factor is a zero of its containing product. -/
theorem finiteHecke_zero_cover {D : DedekindFamily} {H : StripLFamily}
    (P : FiniteHeckeDedekindProduct D H) :
    ZeroCover H.marked (dedekindMarked D) := by
  intro L s hz
  change InCriticalStrip s ∧ H.value L s = 0 at hz
  obtain ⟨i, hi⟩ := P.contains L
  have hfactor : H.value (P.factor L i) s = 0 := by
    rw [hi]
    exact hz.2
  have hprod : (∏ j : Fin (P.count L), H.value (P.factor L j) s) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hfactor
  have hzero := (P.product_identity L s hz.1).trans hprod
  exact ⟨P.extension L, P.zero_readout (P.extension L) s hz.1 hzero⟩

theorem DownwardProviders.dedekind_cover {F : RHFamilyData} (C : DownwardProviders F) :
    ZeroCover (dedekindMarked literalDedekindFamily) (grandMarked F.grand) :=
  C.dedekind.trans C.hecke

theorem DownwardProviders.finiteHecke_cover {F : RHFamilyData} (C : DownwardProviders F) :
    ZeroCover F.finiteHecke.marked (grandMarked F.grand) :=
  (finiteHecke_zero_cover C.classField).trans C.dedekind_cover

theorem literal_character_zero_iff (s : ℂ) :
    CharacterZero s ↔ ∃ D, literalDirichletFamily.nontrivialZero D s := by
  constructor
  · rintro ⟨hl, hu, q, hq, χ, hp, hz⟩
    let _ : NeZero q := hq
    let D : PrimitiveDirichletFactor := ⟨q, hq, χ, hp⟩
    exact ⟨D, ⟨hl, hu⟩, hz⟩
  · rintro ⟨D, hD⟩
    change InCriticalStrip s ∧ D.value s = 0 at hD
    let _ : NeZero D.modulus := D.nonzero
    exact ⟨hD.1.1, hD.1.2, D.modulus, D.nonzero, D.character, D.primitive, hD.2⟩

def selectedExtra :
    selectedFamilies.grand.Datum ⊕ selectedFamilies.motivic.marked.Object → ℂ → Prop :=
  Sum.elim selectedFamilies.grand.nontrivialZero selectedFamilies.motivic.marked.nontrivialZero

/-- The existential split holds at the same complex point in both directions.
It allows the sectors to overlap and assumes no zero-line assertion. -/
theorem selected_split (C : DownwardProviders selectedFamilies) (s : ℂ) :
    (∃ L, selectedUniversal.nontrivialZero L s) ↔
      CharacterZero s ∨ ∃ k, selectedExtra k s := by
  have liftZero {V : UniversalCompletedLFamily}
      (cover : ZeroCover V (grandMarked selectedFamilies.grand))
      (L : V.Object) (hL : V.nontrivialZero L s) : ∃ k, selectedExtra k s := by
    obtain ⟨g, hg⟩ := cover L s hL
    exact ⟨Sum.inl g, hg⟩
  constructor
  · rintro ⟨⟨tag, L⟩, hL⟩
    cases tag with
    | original => exact Or.inl ((literal_character_zero_iff s).mpr ⟨L, hL⟩)
    | grand => exact Or.inr ⟨Sum.inl L, hL⟩
    | generalHecke => exact Or.inr (liftZero C.hecke L hL)
    | representedDedekind => exact Or.inr (liftZero C.dedekind_cover L hL)
    | literalDedekind => exact Or.inr (liftZero C.dedekind_cover L hL)
    | finiteHecke => exact Or.inr (liftZero C.finiteHecke_cover L hL)
    | dirichlet => exact Or.inl ((literal_character_zero_iff s).mpr ⟨L, hL⟩)
    | motivic => exact Or.inr ⟨Sum.inr L, hL⟩
  · rintro (hc | ⟨k, hk⟩)
    · obtain ⟨D, hD⟩ := (literal_character_zero_iff s).mp hc
      exact canonicalDirichletCover literalDirichletFamily selectedFamilies D s hD
    · cases k with
      | inl g => exact canonicalGrandCover literalDirichletFamily selectedFamilies g s hk
      | inr m => exact selectedMotivicCover m s hk

#print axioms finiteHecke_zero_cover
#print axioms DownwardProviders.dedekind_cover
#print axioms DownwardProviders.finiteHecke_cover
#print axioms literal_character_zero_iff
#print axioms selectedExtra
#print axioms selected_split

end Secondgen.Admission.OddURH

end
