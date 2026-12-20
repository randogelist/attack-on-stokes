import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindCyclotomic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO03Grand.Spine.Products
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Products
import LanglandsAssembly.GrandRHArithmeticSkeleton

/-!
Direct descent from one standard automorphic universe.
The matching hypotheses are separate from the zero law. The two
Dirichlet tags use the cyclotomic factorization of Dedekind zeta.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandDirect

open LanglandsAssembly TheEndOfRH GrandReadout
open LanglandsAssembly.GrandRHArithmeticSkeleton

abbrev LiteralLaw : Prop := REPRESENTED_DEDEKIND_RH literalDedekindFamily

variable {U : AutomorphicUniverse}

/-- The trivial GL(1) character of each represented field suffices. -/
theorem literal_of_trivial (h : O04.GL1Model trivialHeckeSector U)
    (cx : GRAND_RH_on U) : LiteralLaw :=
  restrictRH trivialSector_cover (O04.line_of_gl1 h (O04.gl1_of_grand cx))

/-- The conclusion has the signature of LeanerAX.AX_09. -/
theorem dirichlet_of_literal (hd : LiteralLaw)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : χ.LFunction s = 0) :
    s.re = (1 : ℝ) / 2 := by
  have hs : InCriticalStrip s := ⟨h0, h1⟩
  have he := WX02.Tower.level_of_character χ (dvd_refl q) hs hz
  exact hd (WX03.Cyclotomic.continuation q).toLiteralValue s ⟨hs, he⟩

theorem primitive_of_literal (hd : LiteralLaw) :
    UNIVERSAL_RH literalDirichletFamily := by
  intro d s hz
  change PrimitiveDirichletFactor at d
  change InCriticalStrip s ∧ d.value s = 0 at hz
  letI : NeZero d.modulus := d.nonzero
  exact dirichlet_of_literal hd d.modulus d.character s hz.1.1 hz.1.2 hz.2

theorem twist_of_literal (hd : LiteralLaw) (T : WX01.DirichletTwist) {s : ℂ}
    (hs : InCriticalStrip s) (hz : T.value s = 0) : s.re = (1 : ℝ) / 2 := by
  letI : NeZero T.modulus := T.nonzero
  have ht := WX01.twistPoint_strip T.shift hs
  have h := dirichlet_of_literal hd T.modulus T.character
    (WX01.twistPoint T.shift s) ht.1 ht.2 hz
  simpa [WX01.twistPoint] using h

/-- A fixed list of standard factors must describe all the original marks.
The field and factor list precede the variable s. -/
def GrandMatch (G : LanglandsFamily) (U : AutomorphicUniverse) : Prop :=
  ∀ g, ¬ Nonempty (CharacterPresentation (G.nontrivialZero g)) →
    ∃ (K : U.NumberField) (r : ℕ) (n : Fin r → ℕ)
      (π : ∀ i, U.Cuspidal K (n i)),
      (∀ i, 0 < n i) ∧ ∀ s : ℂ, G.nontrivialZero g s ↔
        InCriticalStrip s ∧ (∏ i : Fin r, U.standardL K (n i) (π i) s) = 0

theorem cover_of_match {G : LanglandsFamily} (p : GrandMatch G U) :
    O03.StandardCover G U := by
  intro g h s hs
  obtain ⟨K, r, n, π, pos, marks⟩ := p g h
  obtain ⟨strip, hzero⟩ := (marks s).mp hs
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hzero
  exact ⟨strip, K, n i, pos i, π i, hi⟩

theorem grand_of_cover {G : LanglandsFamily} (hd : LiteralLaw)
    (p : O03.StandardCover G U) (cx : GRAND_RH_on U) :
    TheEndOfRH.GRAND_RH G := by
  intro g s hs
  by_cases hp : Nonempty (CharacterPresentation (G.nontrivialZero g))
  · obtain ⟨P⟩ := hp
    obtain ⟨i, hi⟩ := (P.marks s).mp hs
    obtain ⟨ht, hz⟩ := (CharacterPresentation.term_iff (P.term i) s).mp hi
    exact twist_of_literal hd (P.term i) ht hz
  · obtain ⟨ht, K, n, hn, π, hz⟩ := p g hp s hs
    exact cx K n hn π s ht.1 ht.2 hz

/-- Reinsert the character products using only the supplied literal law. -/
theorem restore (hd : LiteralLaw) (H : StripLFamily)
    (rest : (R03.remainder H).RH) : H.RH := by
  intro L s hs
  change InCriticalStrip s ∧ H.value L s = 0 at hs
  by_cases hp : R03.Presented (H.value L)
  · obtain ⟨n, T, factors⟩ := hp
    have zero := (factors.zero_iff hs.1).mp hs.2
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp zero
    exact twist_of_literal hd (T i) hs.1 hi
  · exact rest ⟨L, hp⟩ s hs

/-- A finite-order remainder can use GL(1) or an actual class-field product. -/
def FiniteMatch (H : StripLFamily) (U : AutomorphicUniverse) : Prop :=
  O04.GL1Model H U ∨ Nonempty (FiniteHeckeDedekindProduct literalDedekindFamily H)

theorem finite_line {H : StripLFamily} (hd : LiteralLaw)
    (p : FiniteMatch H U) (cx : GRAND_RH_on U) : H.RH := by
  rcases p with model | ⟨product⟩
  · exact O04.line_of_gl1 model (O04.gl1_of_grand cx)
  · exact restrictRH (WX03.fixed_of_product product).cover hd

/-- These are identification obligations on the original labels.
No motivic information is used in this record. -/
structure Realization (F : RHFamilyData) (U : AutomorphicUniverse) : Prop where
  fields : O04.GL1Model trivialHeckeSector U
  grand : GrandMatch F.grand U
  hecke : O04.GL1Model (R03.remainder F.hecke) U
  finite : FiniteMatch (R03.remainder F.finiteHecke) U

/-- All tags except the motivic one are accounted for. The unresolved
part of that last tag is necessary as well as sufficient. -/
theorem canonical_iff_motivic {F : RHFamilyData}
    (a : Realization F U) (cx : GRAND_RH_on U) :
    UNIVERSAL_RH (canonicalFamily F) ↔ (R03.remainder F.motivic).RH := by
  constructor
  · intro hu L s hs
    have hm := restrictRH (canonicalMotivicCover literalDirichletFamily (canonicalData F)) hu
    change {L : F.motivic.Object // ¬ R03.Presented (F.motivic.value L)} at L
    exact hm L.val s hs
  · intro hm
    have hd := literal_of_trivial a.fields cx
    have hg := grand_of_cover hd (cover_of_match a.grand) cx
    have hh := restore hd F.hecke (O04.line_of_gl1 a.hecke (O04.gl1_of_grand cx))
    have hf := restore hd F.finiteHecke (finite_line hd a.finite cx)
    have hmot := restore hd F.motivic hm
    rintro ⟨tag, L⟩
    cases tag with
    | original => exact primitive_of_literal hd L
    | dirichlet => exact primitive_of_literal hd L
    | representedDedekind => exact hd L
    | literalDedekind => exact hd L
    | grand => exact hg L
    | generalHecke => exact hh L
    | finiteHecke => exact hf L
    | motivic => exact hmot L

end Secondgen.Admission.OddURH.GrandDirect

end
