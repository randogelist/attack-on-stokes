import KTheta6N.Spine.KThetaHighRankOne

/-!
Actual general row expansion for the frozen high-prime determinant.
Each row chooses either the quotient row or one actual retained pole row.
A repeated pole choice contributes zero. This does not yet prove the
Vandermonde divisibility of general mixed minors or any high-band bound.
Candidate for the external Lean compiler and axiom audit; no local Lean run.
-/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.HighRowExpansion
noncomputable section

/-- One quotient label and one label for every actual retained pole. -/
def labels (n : ℕ) : Finset (Option ℕ) :=
  insert none ((Family.poles n).image some)

/-- The actual contribution of a single choice to a pencil row. -/
def component (n : ℕ) (i : Fin (6*n)) : Option ℕ → (Fin (6*n) → ℚ[X])
  | none => fun j => HighRankOne.quotientMatrix n i j
  | some a => fun j => HighRankOne.poleMatrix n a i j

/-- Remove the row scalar from a chosen pole; quotient rows are unchanged. -/
def scalar (n : ℕ) (i : Fin (6*n)) : Option ℕ → ℚ[X]
  | none => 1
  | some a => HighRankOne.poleWeight n a * HighRankOne.poleVector a i

/-- Chosen row after removing the scalar associated with a pole. -/
def bareRow (n : ℕ) (i : Fin (6*n)) : Option ℕ → (Fin (6*n) → ℚ[X])
  | none => fun j => HighRankOne.quotientMatrix n i j
  | some a => fun j => HighRankOne.poleVector a j

/-- Matrix formed by a choice for each row. -/
def chosenMatrix (n : ℕ) (f : Fin (6*n) → Option ℕ) :
    Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  Matrix.of fun i j => component n i (f i) j

/-- The corresponding matrix with the pole row scalars removed. -/
def bareMatrix (n : ℕ) (f : Fin (6*n) → Option ℕ) :
    Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  Matrix.of fun i j => bareRow n i (f i) j

/-- Summing the concrete choices gives the actual pencil row. -/
theorem component_sum_eq_pencil_row (n : ℕ) (i : Fin (6*n)) :
    (∑ c ∈ labels n, component n i c) = Family.pencil n i := by
  classical
  funext j
  have hnone : (none : Option ℕ) ∉ (Family.poles n).image some := by simp
  have hsum (s : Finset ℕ) :
      (∑ a ∈ s, HighRankOne.poleMatrix n a) i j =
        ∑ a ∈ s, HighRankOne.poleMatrix n a i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]
  simp only [Finset.sum_apply, labels, Finset.sum_insert hnone, component]
  rw [Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
  simp only [component]
  rw [HighRankOne.pencil_eq_quotient_add_poles]
  simp only [Matrix.add_apply]
  rw [hsum]

/-- Full finite row-choice expansion of the actual raw determinant. -/
theorem determinant_row_expansion (n : ℕ) :
    Family.delta n =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin (6*n) => labels n),
        (chosenMatrix n f).det := by
  classical
  have h := (Matrix.detRowAlternating :
      (Fin (6*n) → ℚ[X]) [⋀^Fin (6*n)]→ₗ[ℚ[X]] ℚ[X]).toMultilinearMap.map_sum_finset
      (fun i c => component n i c) (fun _ => labels n)
  have hr : (fun i : Fin (6*n) => ∑ c ∈ labels n, component n i c) =
      Family.pencil n := by
    funext i
    exact component_sum_eq_pencil_row n i
  rw [hr] at h
  change Family.delta n =
    ∑ f ∈ Fintype.piFinset (fun _ : Fin (6*n) => labels n),
      (chosenMatrix n f).det at h
  exact h

/-- The chosen-row determinant separates all actual pole weights. -/
theorem chosen_det_factor (n : ℕ) (f : Fin (6*n) → Option ℕ) :
    (chosenMatrix n f).det =
      (∏ i, scalar n i (f i)) * (bareMatrix n f).det := by
  have he : chosenMatrix n f = Matrix.of
      (fun i j => scalar n i (f i) * bareMatrix n f i j) := by
    ext i j
    cases hf : f i with
    | none => simp [chosenMatrix, bareMatrix, component, scalar, bareRow, hf]
    | some a => simp [chosenMatrix, bareMatrix, component, scalar, bareRow,
        HighRankOne.poleMatrix, Matrix.of_apply, hf]
  rw [he, Matrix.det_mul_column]

/-- If a retained pole is selected in two distinct rows, that term vanishes.
This is the exact no-repeated-pole cancellation needed before applying
higher Vandermonde/minor bounds. -/
theorem duplicate_pole_choice_vanishes (n : ℕ)
    (f : Fin (6*n) → Option ℕ) (i j : Fin (6*n)) (a : ℕ)
    (hij : i ≠ j) (hi : f i = some a) (hj : f j = some a) :
    (chosenMatrix n f).det = 0 := by
  rw [chosen_det_factor]
  have hrows : bareMatrix n f i = bareMatrix n f j := by
    funext k
    simp [bareMatrix, bareRow, hi, hj]
  rw [Matrix.det_zero_of_row_eq hij hrows, mul_zero]

/-- The expansion may be restricted to choices with no repeated pole labels.
The same pole cannot be selected twice in a nonzero determinant term. -/
theorem determinant_row_expansion_without_repetitions (n : ℕ) :
    Family.delta n =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin (6*n) => labels n)).filter
        (fun f => ∀ i j a, f i = some a → f j = some a → i = j),
        (chosenMatrix n f).det := by
  classical
  rw [determinant_row_expansion]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro f hf hnot
  have hbad : ¬ ∀ i j a, f i = some a → f j = some a → i = j := by
    intro hgood
    exact hnot (Finset.mem_filter.mpr ⟨hf, hgood⟩)
  push_neg at hbad
  obtain ⟨i, j, a, hi, hj, hij⟩ := hbad
  exact duplicate_pole_choice_vanishes n f i j a hij hi hj

end
end KTheta.HighRowExpansion
