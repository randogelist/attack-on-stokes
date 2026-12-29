import Mathlib

/-!
# A rank-one determinant test for the fixed-lag comparison

The determinant identity needs only a solution of the system `K y = w`.
Positivity of the determinant of `K` is used in the sign test.
-/

set_option autoImplicit false
noncomputable section

namespace UniversalRHTransfer.FixedLag

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem det_one_sub_outer (w y : ι → ℝ) (t : ℝ) :
    Matrix.det (1 - t • Matrix.vecMulVec y w) = 1 - t * dotProduct w y := by
  calc
    _ = Matrix.det (1 + Matrix.vecMulVec ((-t) • y) w) := by
      rw [Matrix.smul_vecMulVec, neg_smul, sub_eq_add_neg]
    _ = 1 + dotProduct w ((-t) • y) := by
      rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    _ = 1 - t * dotProduct w y := by
      rw [dotProduct_smul, smul_eq_mul, neg_mul, sub_eq_add_neg]

/-- Factoring on the left allows the identity to hold even for singular matrices. -/
theorem rankOne_formula (K : Matrix ι ι ℝ) (w y : ι → ℝ) (t : ℝ)
    (hy : K.mulVec y = w) :
    Matrix.det (K - t • Matrix.vecMulVec w w) =
      Matrix.det K * (1 - t * dotProduct w y) := by
  have hfactor : K - t • Matrix.vecMulVec w w =
      K * (1 - t • Matrix.vecMulVec y w) := by
    rw [mul_sub, mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec, hy]
  rw [hfactor, Matrix.det_mul, det_one_sub_outer]

/-- Real sign comparison for the rank-one update in (617). -/
theorem rankOne_pos_iff (K : Matrix ι ι ℝ) (w y : ι → ℝ) (t : ℝ)
    (hy : K.mulVec y = w) (hk : 0 < K.det) :
    0 < Matrix.det (K - t • Matrix.vecMulVec w w) ↔ t * dotProduct w y < 1 := by
  rw [rankOne_formula K w y t hy, mul_pos_iff_of_pos_left hk, sub_pos]

/-- The entrywise integer cast preserves the determinant sign. -/
theorem int_det_pos_iff (K : Matrix ι ι ℤ) :
    0 < K.det ↔ 0 < (K.map fun z : ℤ => (z : ℝ)).det := by
  rw [← Int.cast_det, Int.cast_pos]

/-- Casting the integer matrix update gives precisely the real matrix update. -/
theorem rankOne_int_cast (K : Matrix ι ι ℤ) (w : ι → ℤ) (t : ℤ) :
    (K - t • Matrix.vecMulVec w w).map (fun z : ℤ => (z : ℝ)) =
      (K.map fun z : ℤ => (z : ℝ)) -
        (t : ℝ) • Matrix.vecMulVec (fun i => (w i : ℝ)) (fun i => (w i : ℝ)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  simp [smul_eq_mul]

/-- Apply the real comparison directly to the determinant computed over the integers. -/
theorem rankOne_int_pos_iff (K : Matrix ι ι ℤ) (w : ι → ℤ) (y : ι → ℝ) (t : ℤ)
    (hy : (K.map fun z : ℤ => (z : ℝ)).mulVec y = fun i => (w i : ℝ))
    (hk : 0 < (K.map fun z : ℤ => (z : ℝ)).det) :
    0 < Matrix.det (K - t • Matrix.vecMulVec w w) ↔
      (t : ℝ) * dotProduct (fun i => (w i : ℝ)) y < 1 := by
  rw [int_det_pos_iff, rankOne_int_cast]
  exact rankOne_pos_iff _ _ y (t : ℝ) hy hk

end UniversalRHTransfer.FixedLag

end
