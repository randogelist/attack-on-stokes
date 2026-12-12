import Mathlib
import KTheta6N.Spine.KTFamily

/-! ## Real Gram determinant and positivity reduction -/

namespace KTheta.Gram

noncomputable section

/-- Entrywise real evaluation of the compact rational polynomial pencil. -/
def evaluated (n : ℕ) (x : ℝ) : Matrix (Fin (6*n)) (Fin (6*n)) ℝ :=
  (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) x).mapMatrix (Family.pencil n)

theorem eval_delta (n : ℕ) (x : ℝ) :
    (Family.delta n).eval₂ (algebraMap ℚ ℝ) x = (evaluated n x).det := by
  exact (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) x).map_det (Family.pencil n)

theorem evaluated_isHermitian (n : ℕ) (x : ℝ) :
    (evaluated n x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have hs : Family.pencil n j i = Family.pencil n i j := by
    simp [Family.pencil, Family.slope, Family.intercept, Matrix.smul_apply,
      Matrix.add_apply, Matrix.map_apply, Nat.add_comm]
  rw [star_trivial]
  exact congrArg (Polynomial.eval₂ (algebraMap ℚ ℝ) x) hs

theorem F_pos_of_posDef (n : ℕ) (x : ℝ) (h : (evaluated n x).PosDef) :
    0 < (Family.F n).eval₂ (algebraMap ℚ ℝ) x := by
  rw [Family.eval_F_eq_scale, eval_delta]
  exact mul_pos (by exact_mod_cast Family.scale_pos n) h.det_pos

/-- The strict quadratic form inequality is the remaining input from the
Hermite integral. Symmetry and determinant evaluation are proved here. -/
theorem F_pos_of_quadratic (n : ℕ) (x : ℝ)
    (hq : ∀ v : Fin (6*n) → ℝ, v ≠ 0 →
      0 < dotProduct (star v) ((evaluated n x).mulVec v)) :
    0 < (Family.F n).eval₂ (algebraMap ℚ ℝ) x :=
  F_pos_of_posDef n x (Matrix.PosDef.of_dotProduct_mulVec_pos (evaluated_isHermitian n x) hq)

theorem F_zero_index : Family.F 0 = 1 := by
  simp [Family.F, Family.scale, Family.delta, Matrix.det_isEmpty]

end

end KTheta.Gram
