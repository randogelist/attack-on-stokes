import KTheta6N.Spine.HighPoleRestriction

/-!
# Exact weight factor for a full pole-set group

Every repeated selected pole label was removed in the audited determinant
expansion.  Consequently a choice with selected set T contains every pole
of T exactly once.  This file factors the product of all selected weights
out of each choice and out of their complete group, without division or
valuation hypotheses.  The remaining sum is not evaluated as complementary
minors and does not yet provide the two Vandermonde gains.
Candidate for the external Lean build and theorem-level axiom audit.
-/

open Finset Polynomial
open scoped BigOperators

namespace KTheta.HighSelectedWeights
noncomputable section

variable {R : Type*} [CommRing R]

/-- Selected rows of an optional pole-label assignment. -/
def activeRows (m : ℕ) (f : Fin m → Option ℕ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => f i ≠ none)

/-- The weight of a selected label; the background label contributes one. -/
def optionWeight (w : ℕ → R) : Option ℕ → R
  | none => 1
  | some a => w a

/-- The row factor after removing the pole weight. -/
def optionVector (m : ℕ) (u : ℕ → Fin m → R) (i : Fin m) : Option ℕ → R
  | none => 1
  | some a => u a i

/-- A nonbackground row has a concrete selected pole label. -/
theorem active_some (m : ℕ) (f : Fin m → Option ℕ) (i : Fin m)
    (hi : i ∈ activeRows m f) : f i = some ((f i).getD 0) := by
  classical
  have hn : f i ≠ none := (Finset.mem_filter.mp hi).2
  cases hfi : f i with
  | none => exact (hn hfi).elim
  | some a => simp [hfi]

/-- Exact reindexing of selected-row weights by their pole labels. -/
theorem weight_product_eq_selected (m : ℕ) (S T : Finset ℕ)
    (w : ℕ → R) (f : Fin m → Option ℕ)
    (hf : f ∈ HighPoleGrouping.poleChoices m S T) :
    (∏ i, optionWeight w (f i)) = ∏ a ∈ T, w a := by
  classical
  have hf' : f ∈ HighPoleGrouping.goodChoices m S ∧
      HighPoleGrouping.selected m S f = T := by
    simpa only [HighPoleGrouping.poleChoices, Finset.mem_filter] using hf
  have hbound := (HighPoleRestriction.goodChoices_iff m S f).mp hf'.1
  have hdrop : (∏ i, optionWeight w (f i)) =
      ∏ i ∈ activeRows m f, optionWeight w (f i) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i hi hnot
    have hnone : f i = none := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    simp [optionWeight, hnone]
  rw [hdrop]
  apply Finset.prod_bij (fun i _ => (f i).getD 0)
  · intro i hi
    have hi' := active_some m f i hi
    have haS : (f i).getD 0 ∈ S := hbound.1 i _ hi'
    have hsel : (f i).getD 0 ∈ HighPoleGrouping.selected m S f :=
      (HighPoleRestriction.mem_selected_iff m S f _).mpr ⟨haS, ⟨i, hi'⟩⟩
    simpa only [hf'.2] using hsel
  · intro i hi j hj heq
    apply hbound.2 i j ((f i).getD 0) (active_some m f i hi)
    rw [heq]
    exact active_some m f j hj
  · intro a ha
    have hasel : a ∈ HighPoleGrouping.selected m S f := by
      simpa only [hf'.2] using ha
    obtain ⟨_, i, hi⟩ := (HighPoleRestriction.mem_selected_iff m S f a).mp hasel
    refine ⟨i, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩
    · simp [hi]
  · intro i hi
    cases hfi : f i with
    | none =>
        have hn : f i ≠ none := (Finset.mem_filter.mp hi).2
        exact (hn hfi).elim
    | some a => simp [optionWeight, hfi]

/-- The chosen-row determinant contains the product of the selected pole
weights, with a fully explicit residual determinant term. -/
theorem choice_det_factor (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (S T : Finset ℕ) (w : ℕ → R) (u v : ℕ → Fin m → R)
    (f : Fin m → Option ℕ) (hf : f ∈ HighPoleGrouping.poleChoices m S T) :
    (DetRankExpansion.chosenMatrix m B w u v f).det =
      (∏ a ∈ T, w a) *
        ((∏ i, optionVector m u i (f i)) *
          (DetRankExpansion.bareMatrix m B v f).det) := by
  have hscalar (i : Fin m) : DetRankExpansion.scalar m w u i (f i) =
      optionWeight w (f i) * optionVector m u i (f i) := by
    cases hfi : f i <;>
      simp [DetRankExpansion.scalar, optionWeight, optionVector, hfi]
  rw [DetRankExpansion.chosen_det_factor]
  calc
    _ = ((∏ i, optionWeight w (f i)) * (∏ i, optionVector m u i (f i))) *
          (DetRankExpansion.bareMatrix m B v f).det := by
      congr 1
      calc
        _ = ∏ i, optionWeight w (f i) * optionVector m u i (f i) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact hscalar i
        _ = (∏ i, optionWeight w (f i)) * (∏ i, optionVector m u i (f i)) := by
          rw [Finset.prod_mul_distrib]
    _ = (∏ a ∈ T, w a) *
          ((∏ i, optionVector m u i (f i)) *
            (DetRankExpansion.bareMatrix m B v f).det) := by
      rw [weight_product_eq_selected m S T w f hf]
      ring

/-- Exact factorization of a complete selected-pole group. This equality
preserves all cancellation between the choices within the group. -/
theorem group_factor (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (S T : Finset ℕ) (w : ℕ → R) (u v : ℕ → Fin m → R) :
    (∑ f ∈ HighPoleGrouping.poleChoices m S T,
      (DetRankExpansion.chosenMatrix m B w u v f).det) =
      (∏ a ∈ T, w a) *
        ∑ f ∈ HighPoleGrouping.poleChoices m S T,
          (∏ i, optionVector m u i (f i)) *
            (DetRankExpansion.bareMatrix m B v f).det := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact choice_det_factor m B S T w u v f hf

/-- The same exact factorization for the selected group in the frozen
pencil. The residual sum retains the actual background and pole vectors. -/
theorem actual_group_factor (n : ℕ) (S T : Finset ℕ) :
    (∑ f ∈ HighPoleGrouping.poleChoices (6*n) S T,
      (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
        (HighRankOne.poleWeight n) (fun a i => HighRankOne.poleVector a i)
        (fun a i => HighRankOne.poleVector a i) f).det) =
      (∏ a ∈ T, HighRankOne.poleWeight n a) *
        ∑ f ∈ HighPoleGrouping.poleChoices (6*n) S T,
          (∏ i, optionVector (6*n) (fun a i => HighRankOne.poleVector a i) i (f i)) *
            (DetRankExpansion.bareMatrix (6*n) (DetRankExpansion.actualResidual n S)
              (fun a i => HighRankOne.poleVector a i) f).det := by
  exact group_factor (6*n) (DetRankExpansion.actualResidual n S) S T
    (HighRankOne.poleWeight n) (fun a i => HighRankOne.poleVector a i)
    (fun a i => HighRankOne.poleVector a i)

end
end KTheta.HighSelectedWeights
