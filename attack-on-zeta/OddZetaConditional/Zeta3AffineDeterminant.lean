import OddZetaConditional.Zeta3ReciprocalCubes

/-!
# Affine dependence of the existing moment determinant

Prepared source, statically reviewed only; no Lean execution has been performed
for this module. Subtracting each preceding row removes `X` from every row
except row zero. Linearity in that row proves the affine identity for all
weights and orders, without an invertibility or positivity hypothesis.

The candidate-to-root corollary still requires an explicitly nonzero slope.
This module does not claim that slope condition or a cofinal certificate.
-/

noncomputable section

namespace AttackOnZeta.Zeta3AffineDeterminant

open Zeta3ReciprocalCubes

/-- Successive row differences of the matrix defining `momentDet w n X`.
Only row zero depends on `X`. -/
def rowDifferenceMatrix (w n : ℕ) (X : ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of <| fun i j => Fin.cases (X - harmonic w j.val)
    (fun k : Fin n => harmonic w (k.val + j.val) -
      harmonic w (k.val + 1 + j.val)) i

/-- Successive row subtraction preserves the determinant. -/
theorem momentDet_eq_rowDifference_det (w n : ℕ) (X : ℚ) :
    momentDet w n X = (rowDifferenceMatrix w n X).det := by
  change (Matrix.of (fun i j : Fin (n + 1) =>
    X - harmonic w (i.val + j.val))).det = (rowDifferenceMatrix w n X).det
  refine Matrix.det_eq_of_forall_row_eq_smul_add_pred
    (fun _ : Fin n => (1 : ℚ)) ?_ ?_
  · intro j
    simp [rowDifferenceMatrix, Matrix.of_apply]
  · intro i j
    simp only [rowDifferenceMatrix, Matrix.of_apply, Fin.cases_succ, Fin.val_succ,
      Fin.val_castSucc, one_mul]
    ring

/-- The `X`-dependence is an update of just row zero. -/
theorem rowDifferenceMatrix_eq_updateRow (w n : ℕ) (X : ℚ) :
    rowDifferenceMatrix w n X =
      (rowDifferenceMatrix w n 0).updateRow 0
        ((rowDifferenceMatrix w n 0) 0 +
          X • (fun _ : Fin (n + 1) => (1 : ℚ))) := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [rowDifferenceMatrix, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, sub_eq_add_neg, add_comm]
  · simp only [Matrix.updateRow_ne (Fin.succ_ne_zero k),
      rowDifferenceMatrix, Matrix.of_apply, Fin.cases_succ]

/-- The coefficient obtained by replacing row zero with the all-ones row. -/
def rowDifferenceSlope (w n : ℕ) : ℚ :=
  ((rowDifferenceMatrix w n 0).updateRow 0
    (fun _ : Fin (n + 1) => (1 : ℚ))).det

/-- Determinant linearity in the only row that contains `X`. -/
theorem rowDifference_det (w n : ℕ) (X : ℚ) :
    (rowDifferenceMatrix w n X).det =
      (rowDifferenceMatrix w n 0).det + X * rowDifferenceSlope w n := by
  rw [rowDifferenceMatrix_eq_updateRow w n X]
  simp only [Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, rowDifferenceSlope]

theorem momentDet_eq_constant_add_mul (w n : ℕ) (X : ℚ) :
    momentDet w n X = momentDet w n 0 + X * rowDifferenceSlope w n := by
  calc
    momentDet w n X = (rowDifferenceMatrix w n X).det :=
      momentDet_eq_rowDifference_det w n X
    _ = (rowDifferenceMatrix w n 0).det + X * rowDifferenceSlope w n :=
      rowDifference_det w n X
    _ = momentDet w n 0 + X * rowDifferenceSlope w n := by
      rw [← momentDet_eq_rowDifference_det w n 0]

/-- The explicit row coefficient is exactly the difference-quotient slope
already used by `determinantRoot`. -/
theorem rowDifferenceSlope_eq (w n : ℕ) :
    rowDifferenceSlope w n = momentDet w n 1 - momentDet w n 0 := by
  have h := momentDet_eq_constant_add_mul w n 1
  simp only [one_mul] at h
  linarith

/-- General affine identity for the actual `momentDet` definition. -/
theorem momentDet_affine (w n : ℕ) (X : ℚ) :
    momentDet w n X = momentDet w n 0 +
      (momentDet w n 1 - momentDet w n 0) * X := by
  rw [momentDet_eq_constant_add_mul w n X, rowDifferenceSlope_eq]
  ring

/-- With nonzero slope, the existing difference-quotient root is the unique
zero of the determinant. The affine identity is now proved, not supplied. -/
theorem momentDet_eq_zero_iff (w n : ℕ) (X : ℚ)
    (hslope : momentDet w n 1 - momentDet w n 0 ≠ 0) :
    momentDet w n X = 0 ↔ X = determinantRoot w n := by
  rw [momentDet_affine w n X]
  unfold determinantRoot
  rw [eq_div_iff hslope]
  constructor <;> intro h <;> nlinarith [h]

theorem momentDet_determinantRoot_eq_zero (w n : ℕ)
    (hslope : momentDet w n 1 - momentDet w n 0 ≠ 0) :
    momentDet w n (determinantRoot w n) = 0 :=
  (momentDet_eq_zero_iff w n (determinantRoot w n) hslope).2 rfl

/-- The normalized reciprocal-cube candidate is the existing determinant root.
The former `haffine` premise is discharged by `momentDet_affine`. -/
theorem candidate_eq_determinantRoot {n : ℕ} (c : Fin (n + 1) → ℚ)
    (hc : IsNormalizedCubeAnnihilator c)
    (hslope : momentDet 3 n 1 - momentDet 3 n 0 ≠ 0) :
    candidate c = determinantRoot 3 n :=
  candidate_eq_determinantRoot_of_affine c hc (momentDet_affine 3 n) hslope

/-! ## The cubic slope is the rational difference-matrix determinant -/

/-- The rational cubic difference matrix obtained after both row and column
subtraction. Positivity is a separate theorem, not an input to this identity. -/
def cubeDifferenceRat (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of <| fun i j => 1 / (((i.val + j.val + 1 : ℕ) : ℚ) ^ 3) -
    1 / (((i.val + j.val + 2 : ℕ) : ℚ) ^ 3)

private def cubeSlopeMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of <| fun i j => Fin.cases (1 : ℚ)
    (fun k : Fin n => -(1 / (((k.val + j.val + 1 : ℕ) : ℚ) ^ 3))) i

private theorem rowDifferenceSlope_matrix_eq (n : ℕ) :
    (rowDifferenceMatrix 3 n 0).updateRow 0
        (fun _ : Fin (n + 1) => (1 : ℚ)) = cubeSlopeMatrix n := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [cubeSlopeMatrix, Matrix.of_apply]
  · simp only [Matrix.updateRow_ne (Fin.succ_ne_zero k),
      rowDifferenceMatrix, cubeSlopeMatrix, Matrix.of_apply, Fin.cases_succ]
    have hindex : k.val + 1 + j.val = k.val + j.val + 1 := by omega
    rw [hindex, Zeta3ReciprocalCubes.harmonic_succ]
    ring

/-- The first row is `(1,0,...,0)` and the lower-right block is the cubic
difference matrix. The lower-left column is retained explicitly. -/
private def cubeBorderedMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of <| fun i j => Fin.cases
    (Fin.cases (1 : ℚ) (fun _ : Fin n => 0) j)
    (fun k : Fin n => Fin.cases
      (-(1 / (((k.val + 1 : ℕ) : ℚ) ^ 3)))
      (fun l : Fin n => cubeDifferenceRat n k l) j) i

private theorem cubeSlopeMatrix_det_eq_bordered (n : ℕ) :
    (cubeSlopeMatrix n).det = (cubeBorderedMatrix n).det := by
  refine Matrix.det_eq_of_forall_col_eq_smul_add_pred
    (fun _ : Fin n => (1 : ℚ)) ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i <;>
      simp [cubeSlopeMatrix, cubeBorderedMatrix, Matrix.of_apply]
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [cubeSlopeMatrix, cubeBorderedMatrix, Matrix.of_apply]
    · simp only [cubeSlopeMatrix, cubeBorderedMatrix, Matrix.of_apply, Fin.cases_succ,
        cubeDifferenceRat, Fin.val_succ, Fin.val_castSucc, one_mul]
      have hindex : k.val + (j.val + 1) + 1 = k.val + j.val + 2 := by omega
      rw [hindex]
      ring

private theorem cubeBorderedMatrix_zero_zero (n : ℕ) :
    cubeBorderedMatrix n 0 0 = 1 := by
  simp only [cubeBorderedMatrix, Matrix.of_apply, Fin.cases_zero]

private theorem cubeBorderedMatrix_zero_succ (n : ℕ) (j : Fin n) :
    cubeBorderedMatrix n 0 j.succ = 0 := by
  simp only [cubeBorderedMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]

private theorem cubeBorderedMatrix_submatrix (n : ℕ) :
    (cubeBorderedMatrix n).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
      cubeDifferenceRat n := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.zero_succAbove,
    cubeBorderedMatrix, Matrix.of_apply, Fin.cases_succ]

private theorem cubeBorderedMatrix_det (n : ℕ) :
    (cubeBorderedMatrix n).det = (cubeDifferenceRat n).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, cubeBorderedMatrix_zero_zero,
    cubeBorderedMatrix_zero_succ, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, cubeBorderedMatrix_submatrix]

/-- Exact finite identification of the cubic row coefficient. -/
theorem rowDifferenceSlope_cube_eq (n : ℕ) :
    rowDifferenceSlope 3 n = (cubeDifferenceRat n).det := by
  calc
    rowDifferenceSlope 3 n = (cubeSlopeMatrix n).det := by
      rw [rowDifferenceSlope, rowDifferenceSlope_matrix_eq]
    _ = (cubeBorderedMatrix n).det := cubeSlopeMatrix_det_eq_bordered n
    _ = (cubeDifferenceRat n).det := cubeBorderedMatrix_det n

/-- The remaining slope hypothesis is precisely nonsingularity of the
explicit rational cubic difference matrix. This equality has no hypotheses. -/
theorem momentDet_slope_eq_cubeDifferenceRat_det (n : ℕ) :
    momentDet 3 n 1 - momentDet 3 n 0 = (cubeDifferenceRat n).det := by
  rw [← rowDifferenceSlope_eq 3 n]
  exact rowDifferenceSlope_cube_eq n

end AttackOnZeta.Zeta3AffineDeterminant
