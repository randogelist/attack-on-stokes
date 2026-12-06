import OddZetaConditional.Zeta3DualAdmission
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A finite inverse-matrix Christoffel edge

For every real parameter strictly above the existing determinant root,
the inverse moment matrix applied to the all-ones vector is the canonical
annihilator divided by the distance to the root. Its all-ones quadratic
form is the reciprocal of that distance.

This module uses the already proved finite matrix threshold and kernel
identities. It assumes no actual-zeta error enclosure, limit theorem,
denominator estimate, or arithmetic cofinality. No asymptotic bridge is
created here.

PREPARED_SOURCE: static preparation only; no native result is claimed
for this new module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3ChristoffelEdge

open scoped BigOperators Matrix
open Zeta3MomentQuadratic

/-- Coefficients of evaluation at one, as a vector rather than a matrix. -/
def onesVector (n : ℕ) : Fin (n + 1) → ℝ := fun _ => 1

theorem momentMatrix_det_pos_of_root_lt (n : ℕ) (X : ℝ)
    (hX : root n < X) : 0 < (momentMatrix n X).det :=
  ((Zeta3DualAdmission.momentMatrix_posDef_iff n X).2 hX).det_pos

/-- The inverse moment column is exactly the normalized annihilator
divided by the parameter's distance from the rational root. -/
theorem inverse_mulVec_ones (n : ℕ) (X : ℝ) (hX : root n < X) :
    (momentMatrix n X)⁻¹ *ᵥ onesVector n =
      fun i => coefficients n i / (X - root n) := by
  have hunit : IsUnit (momentMatrix n X).det :=
    isUnit_iff_ne_zero.mpr (momentMatrix_det_pos_of_root_lt n X hX).ne'
  have hmul : (momentMatrix n X)⁻¹ *ᵥ
      ((momentMatrix n X) *ᵥ coefficients n) = coefficients n := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (momentMatrix n X) hunit, Matrix.one_mulVec]
  have hconstant : (fun _ : Fin (n + 1) => X - root n) =
      (X - root n) • onesVector n := by
    funext i
    simp [onesVector]
  rw [momentMatrix_mulVec_coefficients, hconstant, Matrix.mulVec_smul] at hmul
  funext i
  have hi := congrFun hmul i
  change (X - root n) * ((momentMatrix n X)⁻¹ *ᵥ onesVector n) i =
    coefficients n i at hi
  apply (eq_div_iff (sub_pos.mpr hX).ne').2
  simpa only [mul_comm] using hi

/-- The all-ones inverse quadratic form is the reciprocal of the exact
normalized minimum, at every admissible real parameter. -/
theorem ones_inverse_quadratic (n : ℕ) (X : ℝ) (hX : root n < X) :
    onesVector n ⬝ᵥ ((momentMatrix n X)⁻¹ *ᵥ onesVector n) =
      1 / (X - root n) := by
  rw [inverse_mulVec_ones n X hX]
  change (∑ i, (1 : ℝ) * (coefficients n i / (X - root n))) =
    1 / (X - root n)
  simp only [one_mul]
  rw [← Finset.sum_div, coefficients_sum]

/-- The inverse column represents evaluation at one in the moment
bilinear form: its pairing with any coefficient vector is that vector's sum. -/
theorem inverse_column_reproduces_sum (n : ℕ) (X : ℝ)
    (hX : root n < X) (u : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((momentMatrix n X) *ᵥ
      ((momentMatrix n X)⁻¹ *ᵥ onesVector n)) = ∑ i, u i := by
  have hunit : IsUnit (momentMatrix n X).det :=
    isUnit_iff_ne_zero.mpr (momentMatrix_det_pos_of_root_lt n X hX).ne'
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (momentMatrix n X) hunit, Matrix.one_mulVec]
  change (∑ i, u i * (1 : ℝ)) = ∑ i, u i
  simp only [mul_one]

end AttackOnZeta.Zeta3ChristoffelEdge
