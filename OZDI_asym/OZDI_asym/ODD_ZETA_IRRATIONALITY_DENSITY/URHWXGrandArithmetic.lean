import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandStatistic

/-!
# WX-04 from completed Euler products in the original coordinate

The full sequence is the logarithmic derivative of the factor minus
a convergent prime-power sum. The second sequence can use either the
finite Euler polynomials or the selected statistic with an ordered
comparison. No selected arithmetic product is postulated here.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

variable (A : ∀ g, Completed (selectedFamilies.grand.nontrivialZero g))
    (order : ∀ g, (A g).OrderBound)

/-- Explicit comparison required only for the existing selected statistic. -/
def SelectedMatch : Prop :=
  ∀ g, OrderedMatch (selectedFamilies.grand.primeStatistic g) (A g).data.stat

theorem selectedMatch_of_tests (h : TestMatch (fun g => (A g).data)) : SelectedMatch A :=
  fun g => OrderedMatch.of_tests (h g)

def selected_model_h4_of_products :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (A g).slope
      (arithmetic (A g).data.stat) :=
  fun g => (A g).model (order g)

def selected_h4_of_products (hm : SelectedMatch A) :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (A g).slope (aG g) :=
  fun g => (A g).readout (order g) (hm g)

include order

theorem selectedMatch_iff :
    SelectedMatch A ↔ ∀ g, Reads (selectedFamilies.grand.primeStatistic g)
      (fun j => ∑' i, (A g).completion.critical j i) :=
  forall_congr' (fun g =>
    (A g).match_iff (P := selectedFamilies.grand.primeStatistic g) (order g))

theorem selected_product_budget_iff (hm : SelectedMatch A) :
    (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * ((A g).slope j - aG g j) ≤ 1) ↔
      ∀ g, WX06.MeanTest (bG g) (A g).slope (aG g) :=
  WX06.selected_grand_iff_meanTest (bG := bG) (fG := fun g => (A g).slope) (aG := aG)
    (selected_h4_of_products A order hm)

variable {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}

/-- The constructed statistic already has the literal H-04 type. The
budget here concerns that statistic alone. -/
theorem selected_model_iff_products (C : DownwardProviders selectedFamilies)
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m)) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ g, ∀ J : ℕ, ∃ j ≥ J,
        bG g j * ((A g).slope j - arithmetic (A g).data.stat j) ≤ 1) ∧
      (∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :=
  selected_iff_sparse_budgets (bG := bG) (fG := fun g => (A g).slope)
    (aG := fun g => arithmetic (A g).data.stat) (bM := bM) (fM := fM) (aM := aM)
    C (selected_model_h4_of_products A order) h5

theorem selected_root_of_products (hm : SelectedMatch A)
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * ((A g).slope j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root (bG := bG) (fG := fun g => (A g).slope) (aG := aG)
    (bM := bM) (fM := fM) (aM := aM) h1 h2 h3 (selected_h4_of_products A order hm) h5 h6 h7

#print axioms EulerData.weight_summable
#print axioms EulerData.block_limit
#print axioms Completed.factor_analytic
#print axioms Completed.completion
#print axioms Completed.localEuler
#print axioms Completed.growth
#print axioms Completed.readings
#print axioms Completed.finiteSlope_limit
#print axioms Completed.full_eq
#print axioms orderedMatch_iff
#print axioms corrected_ordered
#print axioms corrected_fails_fixed
#print axioms Completed.ordered_gap
#print axioms selectedMatch_of_tests
#print axioms selectedMatch_iff
#print axioms selected_model_h4_of_products
#print axioms selected_h4_of_products
#print axioms selected_product_budget_iff
#print axioms selected_model_iff_products
#print axioms selected_root_of_products

end Secondgen.Admission.OddURH.GrandReadout

end
