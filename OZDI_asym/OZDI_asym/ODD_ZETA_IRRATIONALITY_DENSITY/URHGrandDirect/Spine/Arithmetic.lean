import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindCyclotomic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindEuler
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

/-- Identify a degree-one entry on the half-plane of absolute convergence. -/
def FieldValues (U : AutomorphicUniverse) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
    DifferentiableOn ℂ (U.standardL k 1 π) ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re → U.standardL k 1 π s = NumberField.dedekindZeta K s

theorem fields_of_values (h : FieldValues U) :
    O04.GL1Model trivialHeckeSector U := by
  intro d
  change LiteralDedekindValue at d
  obtain ⟨K, f, nf, D, he⟩ := d.property
  letI : Field K := f
  letI : NumberField K := nf
  obtain ⟨k, π, hol, val⟩ := h K
  let E : DedekindContinuation K := ⟨U.standardL k 1 π, hol, val⟩
  refine ⟨k, π, WX01.OmitsFactors.of_eq ?_⟩
  intro s hs
  exact (congrFun he s).symm.trans (D.eq_of_strip E hs)

open WX02 in
/-- The factors are fixed before s. Their norm bound and one equality at
2 force the whole Euler product, independently of any zero law. -/
def EulerFields (U : AutomorphicUniverse) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1,
    ∃ a : Place K → ℂ, DifferentiableOn ℂ (U.standardL k 1 π) ({1}ᶜ : Set ℂ) ∧
      (∀ v, ‖a v‖ ≤ 1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (twistedFactor ∅ a s) (U.standardL k 1 π s)) ∧
      ‖U.standardL k 1 π 2‖ = ‖NumberField.dedekindZeta K 2‖

open WX02 in
theorem values_of_euler (h : EulerFields U) : FieldValues U := by
  intro K fld nf
  obtain ⟨k, π, a, hol, ha, hp, he⟩ := h K
  refine ⟨k, π, hol, ?_⟩
  have eq := one_value (Q := (∅ : Finset (Place K))) (a := a)
    (fun v _ => ha v) (hp 2 (by norm_num)) (by simpa [correction] using he)
  intro s hs
  have hv := hp s hs
  rw [eq s] at hv
  simpa [correction] using hv.unique (trivial_euler (∅ : Finset (Place K)) hs)

#print axioms fields_of_values
#print axioms values_of_euler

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

/-- Each field is fixed before a zero is chosen. -/
def FiniteMatch (H : StripLFamily) (U : AutomorphicUniverse) : Prop :=
  O04.GL1Model H U ∨ WX03.FixedCover H

theorem finite_of_product {H : StripLFamily}
    (p : Nonempty (FiniteHeckeDedekindProduct literalDedekindFamily H)) :
    FiniteMatch H U := by
  obtain ⟨P⟩ := p
  exact Or.inr (WX03.fixed_of_product P)

/-- Restrict the field assignment, retaining every factor of the original
product even if some of those labels have character presentations. -/
theorem finite_of_full_product {H : StripLFamily}
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H) :
    FiniteMatch (R03.remainder H) U := by
  right
  intro L
  change {L : H.Object // ¬ R03.Presented (H.value L)} at L
  exact WX03.fixed_of_product P L.val

#print axioms finite_of_product
#print axioms finite_of_full_product

theorem finite_line {H : StripLFamily} (hd : LiteralLaw)
    (p : FiniteMatch H U) (cx : GRAND_RH_on U) : H.RH := by
  rcases p with model | fields
  · exact O04.line_of_gl1 model (O04.gl1_of_grand cx)
  · exact restrictRH fields.cover hd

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
