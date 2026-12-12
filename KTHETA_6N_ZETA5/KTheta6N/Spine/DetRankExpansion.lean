import KTheta6N.Spine.KThetaHighRowExpansion
import KTheta6N.Spine.DetRegroup

/-!
# Determinant row-choice expansion with an arbitrary background

Candidate for the external Windows Lean build and theorem-level axiom audit.
This file gives an arbitrary-size expansion of a matrix with an arbitrary
background plus a finite collection of rank-one terms. It is a general
algebraic edge for the compact KTheta pencil. It does not assert the
Vandermonde divisibility of generalized minors, a p-adic cluster budget,
or the high-prime endpoint.
-/

open Finset
open scoped BigOperators
namespace KTheta.DetRankExpansion
noncomputable section

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- The background label and a label for every selected pole. -/
def labels (S : Finset α) : Finset (Option α) :=
  insert none (S.image some)

/-- A choice contributes either a background row or one rank-one row. -/
def component (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (w : α → R) (u v : α → Fin m → R) (i : Fin m) :
    Option α → (Fin m → R)
  | none => fun j => B i j
  | some a => fun j => w a * u a i * v a j

/-- Scalar factored out of a selected rank-one row. -/
def scalar (m : ℕ) (w : α → R) (u : α → Fin m → R) (i : Fin m) :
    Option α → R
  | none => 1
  | some a => w a * u a i

/-- Row after factoring out the scalar: duplicate pole labels give equal rows. -/
def bareRow (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (v : α → Fin m → R) (i : Fin m) : Option α → (Fin m → R)
  | none => fun j => B i j
  | some a => fun j => v a j

/-- The full background-plus-rank-one matrix. -/
def sumMatrix (m : ℕ) (B : Matrix (Fin m) (Fin m) R) (S : Finset α)
    (w : α → R) (u v : α → Fin m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => B i j + ∑ a ∈ S, w a * u a i * v a j

/-- Matrix obtained from one label choice per row. -/
def chosenMatrix (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (w : α → R) (u v : α → Fin m → R) (f : Fin m → Option α) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => component m B w u v i (f i) j

/-- Choice matrix with each selected rank-one row scalar removed. -/
def bareMatrix (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (v : α → Fin m → R) (f : Fin m → Option α) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => bareRow m B v i (f i) j

/-- Summing all choices in a row gives the corresponding full matrix row. -/
theorem component_sum_eq_row (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (S : Finset α) (w : α → R) (u v : α → Fin m → R) (i : Fin m) :
    (∑ c ∈ labels S, component m B w u v i c) = sumMatrix m B S w u v i := by
  classical
  funext j
  have hnone : (none : Option α) ∉ S.image some := by simp
  simp only [Finset.sum_apply, labels, Finset.sum_insert hnone, component]
  rw [Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
  rfl

/-- The full determinant is the finite sum of the chosen-row determinants. -/
theorem determinant_row_expansion (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (S : Finset α) (w : α → R) (u v : α → Fin m → R) :
    (sumMatrix m B S w u v).det =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin m => labels S),
        (chosenMatrix m B w u v f).det := by
  classical
  have h := (Matrix.detRowAlternating :
      (Fin m → R) [⋀^Fin m]→ₗ[R] R).toMultilinearMap.map_sum_finset
      (fun i c => component m B w u v i c) (fun _ => labels S)
  have hr : (fun i : Fin m => ∑ c ∈ labels S, component m B w u v i c) =
      sumMatrix m B S w u v := by
    funext i
    exact component_sum_eq_row m B S w u v i
  rw [hr] at h
  change (sumMatrix m B S w u v).det =
    ∑ f ∈ Fintype.piFinset (fun _ : Fin m => labels S),
      (chosenMatrix m B w u v f).det at h
  exact h

/-- Each selected pole-row scalar factors out of its choice determinant. -/
theorem chosen_det_factor (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (w : α → R) (u v : α → Fin m → R) (f : Fin m → Option α) :
    (chosenMatrix m B w u v f).det =
      (∏ i, scalar m w u i (f i)) * (bareMatrix m B v f).det := by
  have he : chosenMatrix m B w u v f = Matrix.of
      (fun i j => scalar m w u i (f i) * bareMatrix m B v f i j) := by
    ext i j
    cases hf : f i with
    | none => simp [chosenMatrix, bareMatrix, component, scalar, bareRow, hf]
    | some a => simp [chosenMatrix, bareMatrix, component, scalar, bareRow, hf]
  rw [he, Matrix.det_mul_column]

/-- Selecting one rank-one label in two distinct rows gives a zero term. -/
theorem duplicate_label_vanishes (m : ℕ) (B : Matrix (Fin m) (Fin m) R)
    (w : α → R) (u v : α → Fin m → R) (f : Fin m → Option α)
    (i j : Fin m) (a : α) (hij : i ≠ j)
    (hi : f i = some a) (hj : f j = some a) :
    (chosenMatrix m B w u v f).det = 0 := by
  rw [chosen_det_factor]
  have hrows : bareMatrix m B v f i = bareMatrix m B v f j := by
    funext k
    simp [bareMatrix, bareRow, hi, hj]
  rw [Matrix.det_zero_of_row_eq hij hrows, mul_zero]

/-- All repeated pole labels can be omitted from the determinant expansion. -/
theorem determinant_without_repetitions (m : ℕ)
    (B : Matrix (Fin m) (Fin m) R) (S : Finset α)
    (w : α → R) (u v : α → Fin m → R) :
    (sumMatrix m B S w u v).det =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin m => labels S)).filter
        (fun f => ∀ i j a, f i = some a → f j = some a → i = j),
        (chosenMatrix m B w u v f).det := by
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
  exact duplicate_label_vanishes m B w u v f i j a hij hi hj

/-- The actual pencil with one arbitrary finite pole collection removed.
Its integrality is a separate hypothesis in subsequent valuation arguments. -/
def actualResidual (n : ℕ) (S : Finset ℕ) :
    Matrix (Fin (6*n)) (Fin (6*n)) (Polynomial ℚ) :=
  Family.pencil n - DetRegroup.poleClass n S

/-- Adding the selected actual pole rows back gives exactly the frozen pencil. -/
theorem actual_sumMatrix_eq_pencil (n : ℕ) (S : Finset ℕ) :
    sumMatrix (6*n) (actualResidual n S) S (HighRankOne.poleWeight n)
      (fun a i => HighRankOne.poleVector a i)
      (fun a i => HighRankOne.poleVector a i) = Family.pencil n := by
  classical
  have hsum (i j : Fin (6*n)) :
      (∑ a ∈ S, HighRankOne.poleMatrix n a) i j =
        ∑ a ∈ S, HighRankOne.poleMatrix n a i j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]
  ext i j
  simp only [sumMatrix, Matrix.of_apply, actualResidual, Matrix.sub_apply,
    DetRegroup.poleClass]
  rw [hsum]
  simp only [HighRankOne.poleMatrix, Matrix.of_apply]
  abel

/-- Exact arbitrary-pole choice expansion for the actual compact determinant.
Repeated selected pole labels are absent. No valuation bound is asserted. -/
theorem actual_determinant_without_repetitions (n : ℕ) (S : Finset ℕ) :
    Family.delta n =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin (6*n) => labels S)).filter
        (fun f => ∀ i j a, f i = some a → f j = some a → i = j),
        (chosenMatrix (6*n) (actualResidual n S) (HighRankOne.poleWeight n)
          (fun a i => HighRankOne.poleVector a i)
          (fun a i => HighRankOne.poleVector a i) f).det := by
  have h := determinant_without_repetitions (6*n) (actualResidual n S) S
    (HighRankOne.poleWeight n)
    (fun a i => HighRankOne.poleVector a i)
    (fun a i => HighRankOne.poleVector a i)
  rw [actual_sumMatrix_eq_pencil] at h
  exact h

end
end KTheta.DetRankExpansion
