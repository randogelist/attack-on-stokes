import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProjectAttachment.Spine.Fields
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProjectAttachment.Spine.Characters
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProjectAttachment.Spine.Brauer
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cyclotomic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockRecord

/-!
# Arithmetic inputs for the selected RH family

Each theorem exposes the arithmetic data it still needs. The project
axioms for class-field products and Brauer orders are used only by the
specialization in the parent module.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ProjectAttachment

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open WX06 SelectedRealization

variable {A : Completions}

def GrandTest {Z : ℂ → Prop} (a : GrandReadout.Completed Z) : Prop :=
  CharacterMatch a ∨ ∃ p : Polar a, WeightedLower p.error

theorem GrandTest.line {Z : ℂ → Prop} {a : GrandReadout.Completed Z} (h : GrandTest a) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  rcases h with hc | ⟨p, hp⟩
  · exact character_line a hc
  · exact p.line hp

/-- Only one lift for this field and its own Grand test enter this proof. -/
theorem field_of_lift {K : Type} [Field K] [NumberField K]
    {L : Label} (v : SelectedRealization.Lift A L)
    (hl : WX02.ClassTest.Same v.row.coeff (WX01.idealCounts K))
    (test : GrandTest (A v.g)) : DedekindFieldRH K := by
  obtain ⟨D⟩ := continuation_of_exact v.row hl
  obtain ⟨ha, hp⟩ := (WX02.ClassTest.checked_iff K _).mpr hl
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION D ?_
  intro s hs hz
  rw [v.row.identify D ha hp s hs] at hz
  apply test.line s
  apply ((A v.g).marks s).mpr
  have he := v.strip s hs
  rw [hz, mul_zero] at he
  unfold SelectedRealization.Lift.T at he
  exact (mul_eq_zero.mp he).resolve_left (v.unit s hs.1)

/-- A field can choose its own completion data. The tests need only
hold on the chosen objects. There is no global Hecke coverage input. -/
theorem all_fields_of_lifts
    (fields : ∀ (K : Type) [Field K] [NumberField K],
      ∃ (C : Completions) (L : Label) (v : SelectedRealization.Lift C L),
        WX02.ClassTest.Same v.row.coeff (WX01.idealCounts K) ∧ GrandTest (C v.g)) :
    ALL_FIELD_DEDEKIND_RH := by
  intro K f nf
  obtain ⟨C, L, v, hl, ht⟩ := fields K
  exact field_of_lift v hl ht

abbrev ProductInput :=
  FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke

abbrev OrderInput :=
  BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin

/-- Fill the existing record from the supplied arithmetic data. -/
def coverage (r : Lifts A) (h : AllIdealRows r) (P : ProductInput) (b : OrderInput) :
    ExactFamilyCoverage selectedUniversal selectedFamilies where
  grand := selectedGrandEmbedding
  hecke := hecke r
  dedekind := dedekind_exact r ((all_iff r).mp h).1
  allFields := {
    continuation := ((all_iff r).mp h).2
    zero_cover := by
      intro K f nf D s hs hz
      exact ⟨D.toLiteralValue, hs, hz⟩ }
  classField := P
  brauer := b
  cyclotomic := WX03.Cyclotomic.supply
  motivic := selectedMotivicCover

theorem grand_line (test : ∀ g, GrandTest (A g)) : GRAND_RH selectedFamilies.grand :=
  fun g => (test g).line

theorem other_of_product (P : ProductInput) :
    WX03.OtherZeros selectedFamilies.finiteHecke :=
  (WX03.cover_iff_other_zeros _).mp (WX03.fixed_of_product P).cover

/-- Direct descent through the historical exact coverage record. -/
theorem tree (r : Lifts A) (h : AllIdealRows r) (P : ProductInput) (b : OrderInput)
    (test : ∀ g, GrandTest (A g)) (orders : ∀ m, WX05.OrderCase m) :
    RHOnlyResults selectedUniversal selectedFamilies := by
  have hu := full_of_line r (rows_of_ideal r ((all_iff r).mp h).1)
    (grand_line (A := A) test) (other_of_product P) orders
  exact RH_DOWNWARDS_CHAIN selectedUniversal selectedFamilies (coverage r h P b) hu

/-- The selected finite-Hecke product is literal on this route. -/
theorem tree_native (r : Lifts A) (h : AllIdealRows r)
    (mixed : WX03.MixedSupply selectedFamilies.finiteHecke)
    (B : NativeArtinMeromorphicFamily)
    (P : BrauerGermFactorization selectedFamilies.finiteHecke B)
    (R : NativeArtinOrderReadout selectedFamilies.artin B)
    (test : ∀ g, GrandTest (A g)) (orders : ∀ m, WX05.OrderCase m) :
    RHOnlyResults selectedUniversal selectedFamilies :=
  tree r h (WX03.mixedProduct mixed) (brauerOfGerms B P R) test orders

/-- For the represented motivic sector it suffices to detect a hypothetical
off-line mark by a nonzero signed order at that point. -/
def MotivicDetection : Prop :=
  ∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → s.re ≠ (1:ℝ)/2 →
    ∃ a, selectedFamilies.artin.signedOrder a s ≠ 0

theorem tree_detect (r : Lifts A) (h : AllIdealRows r) (P : ProductInput) (b : OrderInput)
    (test : ∀ g, GrandTest (A g)) (detect : MotivicDetection) :
    RHOnlyResults selectedUniversal selectedFamilies := by
  let C := coverage r h P b
  have hg := grand_line (A := A) test
  have hh := GRAND_TO_GENERAL_HECKE selectedFamilies.grand selectedFamilies.hecke C.hecke hg
  have hd := GENERAL_HECKE_TO_REPRESENTED_DEDEKIND selectedFamilies.hecke
    literalDedekindFamily C.dedekind hh
  have hf := DEDEKIND_TO_FINITE_HECKE literalDedekindFamily selectedFamilies.finiteHecke P hd
  have ha := FINITE_HECKE_TO_ARTIN selectedFamilies.finiteHecke selectedFamilies.artin b hf
  have hu : UNIVERSAL_RH selectedUniversal := by
    refine (WX03.selected_iff_other_zeros C.hecke C.dedekind (other_of_product P)).mpr ⟨hg, ?_⟩
    intro m s hs
    by_contra hn
    obtain ⟨a, hsig⟩ := detect m s hs hn
    exact hn (ha a s hs.1 hsig)
  exact RH_DOWNWARDS_CHAIN selectedUniversal selectedFamilies C hu

/-- When both represented strip sectors have Dirichlet block models,
the zero covers alone suffice. No literal block product is asserted. -/
theorem tree_blocks (r : Lifts A) (h : AllIdealRows r)
    (F : WX03.BlockModel selectedFamilies.finiteHecke)
    (M : WX03.BlockModel selectedFamilies.motivic)
    (b : OrderInput) (test : ∀ g, GrandTest (A g)) :
    RHOnlyResults selectedUniversal selectedFamilies := by
  obtain ⟨hi, e⟩ := (all_iff r).mp h
  have hg := grand_line (A := A) test
  have hh := GRAND_TO_GENERAL_HECKE selectedFamilies.grand selectedFamilies.hecke (hecke r) hg
  have hd := GENERAL_HECKE_TO_REPRESENTED_DEDEKIND selectedFamilies.hecke
    literalDedekindFamily (dedekind_exact r hi) hh
  have hu : UNIVERSAL_RH selectedUniversal :=
    (WX03.canonical_iff_of_cover selectedFamilies (hecke r) (dedekind_exact r hi)
      F.record_cover).mpr ⟨hg, restrictRH M.record_cover hd⟩
  exact canonical_spine selectedFamilies hu e b

/-- Retain W18's image and residual test. Extending the same pole rows
to all fields supplies continuation. This route needs only OtherZeros. -/
theorem tree_image (r : Lifts A) (p : ∀ g, Polar (A g)) (fields : AllFieldRows r p)
    {S : AutomorphicData} (P : PrimeCayleyContinuationInputs S) (e : Encoding A S)
    (test : ∀ g, ¬ (RegularRight (S.standardL (e.encode g)) ∧
      AfterRemoval (S.standardL (e.encode g))) → WeightedLower (p g).error)
    (hz : WX03.OtherZeros selectedFamilies.finiteHecke)
    (orders : ∀ m, WX05.OrderCase m) (b : OrderInput) :
    RHOnlyResults selectedUniversal selectedFamilies ∧ Nonempty GrandImage := by
  have hf : FieldRows r p := by
    intro K f nf _
    exact fields K
  obtain ⟨_, _, _, ⟨G⟩, _, hu⟩ := selected_realization A r p hf P e test hz orders
  have hi := (all_fitted_iff r p (WX02.ClassTest.noOne_of_image G)).mp fields
  exact ⟨canonical_spine selectedFamilies hu ((all_iff r).mp hi).2 b, ⟨G⟩⟩

#print axioms field_of_lift
#print axioms all_fields_of_lifts
#print axioms WX03.Cyclotomic.supply
#print axioms coverage
#print axioms tree
#print axioms tree_native
#print axioms tree_detect
#print axioms tree_blocks
#print axioms tree_image

end Secondgen.Admission.OddURH.ProjectAttachment

end
