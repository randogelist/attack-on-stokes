import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Rational

/-!
# WX-03. The two zero statements in revision 5, Section 37

The field in FixedCover precedes the zero. In ZeroCover it may
depend on the zero. Neither construction below manufactures an
identification of the Dedekind reading with a selected product.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

/-- U(H) in BX-18. -/
def FixedCover (H : StripLFamily) : Prop :=
  ∀ L : H.Object, ∃ d : LiteralDedekindValue,
    ∀ s, InCriticalStrip s → H.value L s = 0 → d.val s = 0

theorem fixed_of_product {H : StripLFamily}
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H) : FixedCover H :=
  fun L => ⟨P.extension L, fun _ hs hz => extension_zero P L hs hz⟩

theorem FixedCover.cover {H : StripLFamily} (h : FixedCover H) :
    ZeroCover H.marked (dedekindMarked literalDedekindFamily) := by
  intro L s hs
  change InCriticalStrip s ∧ H.value L s = 0 at hs
  obtain ⟨d, hd⟩ := h L
  exact ⟨d, hs.1, hd s hs.1 hs.2⟩

/-- Includes imprimitive Dirichlet series and arbitrary additional
finite Euler deletions with coefficients of modulus at most one. -/
def RationalAt (H : StripLFamily) (L : H.Object) : Prop :=
  ∃ D : PrimitiveDirichletFactor, WX01.OmitsFactors (H.value L) D.value

theorem RationalAt.of_character {H : StripLFamily} {L : H.Object}
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h : StripMatch (H.value L) χ.LFunction) : RationalAt H L := by
  have hol : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
    fun s hs => (χ.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt
  obtain ⟨D, _, S, b, a, hb, he⟩ := WX01.conductor_model χ
  exact ⟨D, S, b, a, hb, fun s hs => (h.eq (H.holomorphic L) hol hs).trans (he s hs)⟩

theorem RationalAt.fixed {H : StripLFamily} {L : H.Object} (h : RationalAt H L) :
    ∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → H.value L s = 0 → d.val s = 0 := by
  obtain ⟨D, hd⟩ := h
  exact Cyclotomic.omitted_zeros D hd

theorem fixed_iff_outside_rational (H : StripLFamily) :
    FixedCover H ↔ ∀ L : H.Object, ¬ RationalAt H L → ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → H.value L s = 0 → d.val s = 0 := by
  constructor
  · exact fun h L _ => h L
  · intro h L
    by_cases hr : RationalAt H L
    · exact hr.fixed
    · exact h L hr

/-- The weaker, pointwise residual condition. -/
def OtherZeros (H : StripLFamily) : Prop :=
  ∀ L : H.Object, ¬ RationalAt H L → ∀ s, InCriticalStrip s → H.value L s = 0 →
    ∃ d : LiteralDedekindValue, d.val s = 0

theorem cover_iff_other_zeros (H : StripLFamily) :
    ZeroCover H.marked (dedekindMarked literalDedekindFamily) ↔ OtherZeros H := by
  constructor
  · intro h L _ s hs hz
    obtain ⟨d, hd⟩ := h L s ⟨hs, hz⟩
    change InCriticalStrip s ∧ (show LiteralDedekindValue from d).val s = 0 at hd
    exact ⟨d, hd.2⟩
  · intro h L s hs
    change InCriticalStrip s ∧ H.value L s = 0 at hs
    by_cases hr : RationalAt H L
    · obtain ⟨d, hd⟩ := hr.fixed
      exact ⟨d, hs.1, hd s hs.1 hs.2⟩
    · obtain ⟨d, hd⟩ := h L hr s hs.1 hs.2
      exact ⟨d, hs.1, hd⟩

/-- Section 37.2. Repeat the canonical split using only same-point
coverage in the finite Hecke tag. The original provider stays unchanged. -/
theorem canonical_iff_of_cover (F : RHFamilyData)
    (h1 : ZeroCover F.hecke.marked (grandMarked F.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) F.hecke.marked)
    (hz : ZeroCover F.finiteHecke.marked (dedekindMarked literalDedekindFamily)) :
    UNIVERSAL_RH (canonicalFamily F) ↔ GRAND_RH F.grand ∧ UNIVERSAL_RH F.motivic.marked := by
  constructor
  · intro h
    exact ⟨restrictRH (canonicalGrandCover literalDirichletFamily (canonicalData F)) h,
      restrictRH (canonicalMotivicCover literalDirichletFamily (canonicalData F)) h⟩
  · rintro ⟨hg, hm⟩
    have hh := GRAND_TO_GENERAL_HECKE F.grand F.hecke h1 hg
    have hd := GENERAL_HECKE_TO_REPRESENTED_DEDEKIND F.hecke literalDedekindFamily h2 hh
    have hf := restrictRH hz hd
    rintro ⟨tag, L⟩
    cases tag with
    | original => exact literal_dirichlet_line L
    | grand => exact hg L
    | generalHecke => exact hh L
    | representedDedekind => exact hd L
    | literalDedekind => exact hd L
    | finiteHecke => exact hf L
    | dirichlet => exact literal_dirichlet_line L
    | motivic => exact hm L

theorem selected_iff_other_zeros
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (hz : OtherZeros selectedFamilies.finiteHecke) :
    UNIVERSAL_RH selectedUniversal ↔
      GRAND_RH selectedFamilies.grand ∧ UNIVERSAL_RH selectedFamilies.motivic.marked :=
  canonical_iff_of_cover selectedFamilies h1 h2 ((cover_iff_other_zeros _).mpr hz)

end Secondgen.Admission.OddURH.WX03

end
