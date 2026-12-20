import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockSplit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitTrace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03WholeFields
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03PlaceModel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridCheck

/-!
# WX-03. WX-I03 with varying base fields at the selected family

The chosen factor list is fixed before evaluating the product. A
positive search uses a Galois field and a sufficient set of indices
for a finite part of the actual selected family. The hypotheses here
are additional arithmetic data for that family.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

variable (M : EulerModel selectedFamilies.finiteHecke)

def selected_search (h : ∀ L, ∃ k, M.Found L k) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  (M.lists_of_search h).shortest

theorem selected_search_value (h : ∀ L, ∃ k, M.Found L k) (d : LiteralDedekindValue) :
    (selected_search M h).dedekindValue d = d.val := rfl

theorem selected_search_minimal (h : ∀ L, ∃ k, M.Found L k)
    (L : selectedFamilies.finiteHecke.Object)
    (Q : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (hq : ∀ d : LiteralDedekindValue, Q.dedekindValue d = d.val) :
    (selected_search M h).count L ≤ Q.count L :=
  (M.lists_of_search h).shortest_le L Q hq

theorem selected_search_cover (h : ∀ L, ∃ k, M.Found L k) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (selected_search M h)

theorem selected_search_iff (hl : M.Local) :
    (∃ Q : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke,
      ∀ d : LiteralDedekindValue, Q.dedekindValue d = d.val) ↔ ∀ L, ∃ k, M.Found L k :=
  ListsExist.literal_iff.trans (M.local_iff hl).symm

section Common

variable {B : Type} [Field B] [NumberField B] [IsGalois ℚ B] (hb : M.Over B)
    (hf : M.FiniteRows) {S : Finset ℕ} (hs : M.Sufficient B S)

def selected_probes (h : ∀ L, (M.preview hf B S L).Nonempty) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  ((M.complete_iff hb hf hs).mp h).shortest

theorem selected_probes_value (h : ∀ L, (M.preview hf B S L).Nonempty)
    (d : LiteralDedekindValue) :
    (selected_probes M hb hf hs h).dedekindValue d = d.val := rfl

theorem selected_probes_count (h : ∀ L, (M.preview hf B S L).Nonempty)
    (L : selectedFamilies.finiteHecke.Object) :
    IsLeast (↑(M.preview hf B S L) : Set ℕ) ((selected_probes M hb hf hs h).count L) :=
  M.count_min hb hf hs ((M.complete_iff hb hf hs).mp h) L

include hb in
theorem selected_no_literal_iff :
    (¬ ∃ Q : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke,
      ∀ d : LiteralDedekindValue, Q.dedekindValue d = d.val) ↔
      ∃ n L, M.preview hf B (EulerModel.through n) L = ∅ :=
  (not_congr ListsExist.literal_iff).trans (M.rejection_iff hb hf)

end Common

section Roots

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1)

include h1 h2 h4 h5 h6 h7 in
theorem selected_root_search (h : ∀ L, ∃ k, M.Found L k) : UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (selected_search M h) h4 h5 h6 h7

include h1 h2 in
theorem selected_orders_search (h : ∀ L, ∃ k, M.Found L k)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, selected_search M h⟩ rhoG GI orders

end Roots

/-- Supply the literal product directly to the joint grid composition.
No extra prime span assumption enters the provider. -/
theorem selected_joint_search
    (D : ∀ g, GrandReadout.Completion (selectedFamilies.grand.nontrivialZero g))
    {d : WX01.GridSamples trivialHeckeSector} {a : WX01.GridSamples selectedFamilies.hecke}
    {b : WX01.GridSamples (WX01.GrandValues.ofCompletion (F := selectedFamilies.grand) D).family}
    (hg : WX01.JointGrids d a b) (h : ∀ L, ∃ k, M.Found L k)
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders
    (WX01.selected_joint_providers (WX01.GrandValues.ofCompletion (F := selectedFamilies.grand) D)
      hg (selected_search M h))
    (fun g => (D g).fe.reflectLeft (D g).marks) GI orders

#check EulerRow
#check EulerModel
#check EulerModel.ConstantAt
#check EulerModel.Over
#check EulerModel.Local
#check EulerModel.Found
#check EulerModel.FiniteRows
#check EulerModel.Sufficient
#check EulerModel.PrimeSpan
#check PlacePresentation
#check selected_search
#check selected_probes
#check selected_root_search
#check selected_orders_search
#check selected_joint_search

#print axioms Descent.row_congr
#print axioms Descent.split_congr
#print axioms Descent.split_outside
#print axioms Descent.subfields_finite
#print axioms Descent.capture_of_split
#print axioms Descent.embeds_of_equal
#print axioms EulerRow.equal_coeff
#print axioms EulerRow.field_iff
#print axioms EulerModel.fixed_iff
#print axioms EulerModel.split_sum
#print axioms EulerModel.target
#print axioms EulerModel.hits_iff
#print axioms EulerModel.test
#print axioms EulerModel.bound
#print axioms EulerModel.length_iff
#print axioms PlacePresentation.first_at_split
#print axioms PlacePresentation.over
#print axioms LeadingOrder.unique
#print axioms LeadingOrder.product
#print axioms EulerModel.pole_sum
#print axioms Probes.small
#print axioms Probes.Resolves.eval
#print axioms Probes.Resolves.recover
#print axioms EulerModel.probe_bound
#print axioms EulerModel.sample_iff
#print axioms SumSearch.mem_steps
#print axioms SumSearch.step_bound
#print axioms SumSearch.indexed
#print axioms EulerModel.mem_letters
#print axioms EulerModel.mem_exact
#print axioms ListsExist.shortest
#print axioms ListsExist.shortest_le
#print axioms EulerModel.literal_iff
#print axioms EulerModel.spectrum_eq
#print axioms EulerModel.survives
#print axioms EulerModel.antitone
#print axioms EulerModel.stabilizes
#print axioms EulerModel.rejection_iff
#print axioms EulerModel.finite_common
#print axioms EulerModel.common_of_finite_rows
#print axioms EulerModel.finite_witness
#print axioms EulerModel.found_iff
#print axioms EulerModel.local_iff
#print axioms EulerModel.search_iff
#print axioms Probes.classes_iff
#print axioms EulerModel.compared_iff
#print axioms EulerModel.trace_iff
#print axioms EulerModel.mixed_iff
#print axioms WholeFields.count
#print axioms WholeFields.trivial_count
#print axioms BlockModel.local_model
#print axioms BlockModel.compare
#print axioms BlockModel.compare_prefix
#print axioms selected_search_value
#print axioms selected_search_minimal
#print axioms selected_search_cover
#print axioms selected_search_iff
#print axioms selected_probes_value
#print axioms selected_probes_count
#print axioms selected_no_literal_iff
#print axioms selected_root_search
#print axioms selected_orders_search
#print axioms selected_joint_search

end Secondgen.Admission.OddURH.WX03

end
