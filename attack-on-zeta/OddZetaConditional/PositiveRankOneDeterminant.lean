import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Rank-one determinant pencils over positive definite real matrices

The matrix determinant lemma is specialized to a literal rank-one update.
For a positive definite real matrix the coefficient of the scalar shift is
strictly positive for every nonzero update vector. These are generic finite
matrix edges; the actual Euler--Hankel identification is supplied separately.

No research axiom or unfinished proof is declared. PREPARED_SOURCE until a
matching assigned native work check is recorded.
-/

set_option autoImplicit false

noncomputable section

open scoped Matrix

namespace AttackOnZeta.PositiveRankOneDeterminant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant lemma with a literal outer-product matrix. -/
theorem det_add_rankOne (H : Matrix n n ℝ) (hH : IsUnit H.det)
    (u v : n → ℝ) :
    Matrix.det (fun i j => H i j + u i * v j) =
      H.det * (1 + v ⬝ᵥ (H⁻¹ *ᵥ u)) := by
  change (H + Matrix.vecMulVec u v).det = _
  rw [Matrix.vecMulVec_eq Unit,
    Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hH]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.replicateRow_mul_replicateCol_apply]

/-- A positive definite matrix gives the exact affine rank-one pencil. -/
theorem det_rankOne_shift (H : Matrix n n ℝ) (hH : H.PosDef)
    (u : n → ℝ) (t : ℝ) :
    Matrix.det (fun i j => H i j + t * u i * u j) =
      H.det * (1 + t * (u ⬝ᵥ (H⁻¹ *ᵥ u))) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).1 hH.isUnit
  have h := det_add_rankOne H hdet (t • u) u
  simpa only [Matrix.mulVec_smul, dotProduct_smul, Pi.smul_apply,
    smul_eq_mul] using h

/-- The slope of the affine determinant pencil is positive. -/
theorem rankOne_slope_pos (H : Matrix n n ℝ) (hH : H.PosDef)
    (u : n → ℝ) (hu : u ≠ 0) :
    0 < H.det * (u ⬝ᵥ (H⁻¹ *ᵥ u)) := by
  have hmass : 0 < u ⬝ᵥ (H⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hH.inv.dotProduct_mulVec_pos hu
  exact mul_pos hH.det_pos hmass

end AttackOnZeta.PositiveRankOneDeterminant

end
