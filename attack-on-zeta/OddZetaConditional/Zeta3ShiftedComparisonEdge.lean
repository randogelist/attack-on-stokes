import OddZetaConditional.Zeta3CauchyComparison

/-!
# A sharper finite reciprocal-cube comparison

The adjacent Cauchy product telescopes with a strictly positive remainder.
This edge is independent of the shifted beta optimizer. The later bridge
will take limits and insert a normalized optimizer into the actual moment
minimum; neither of those connections is assumed here.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3ShiftedComparisonEdge

open Zeta3CauchyPositivity Zeta3CauchyComparison
open scoped BigOperators Matrix

private theorem shiftedHilbert_entry (m : ℕ) (a : ℝ) (i j : Fin m) :
    shiftedHilbert m a i j =
      1 / ((i.val : ℝ) + (j.val : ℝ) + a) := rfl

def productKernel (m : ℕ) (a : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  shiftedHilbert m a ⊙ shiftedHilbert m (a + 1)

def shiftedBetaMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • productKernel m 2

theorem productKernel_apply (m : ℕ) (a : ℝ) (i j : Fin m) :
    productKernel m a i j =
      1 / (((i.val : ℝ) + (j.val : ℝ) + a) *
        ((i.val : ℝ) + (j.val : ℝ) + (a + 1))) := by
  simp only [productKernel, shiftedHilbert_entry, Matrix.hadamard_apply,
    one_div, mul_inv_rev]
  ring

theorem shiftedBetaMatrix_apply (m : ℕ) (i j : Fin m) :
    shiftedBetaMatrix m i j =
      1 / (2 * ((i.val : ℝ) + (j.val : ℝ) + 2) *
        ((i.val : ℝ) + (j.val : ℝ) + 3)) := by
  simp only [shiftedBetaMatrix, Matrix.smul_apply, smul_eq_mul,
    productKernel_apply]
  norm_num only
  simp only [one_div, mul_inv_rev]
  ring

theorem productKernel_posDef (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (productKernel m a).PosDef := by
  exact (shiftedHilbert_posDef m a ha).hadamard
    (shiftedHilbert_posDef m (a + 1) (by linarith))

theorem shiftedBetaMatrix_posDef (m : ℕ) :
    (shiftedBetaMatrix m).PosDef := by
  exact (productKernel_posDef m 2 (by norm_num)).smul
    (by norm_num : (0 : ℝ) < 1 / 2)

/-- This comparison will control the boundary term in the future limit. -/
theorem product_square_gap_identity (m : ℕ) (a : ℝ) (ha : 0 < a) :
    squareKernel m a - productKernel m a =
      squareKernel m a ⊙ shiftedHilbert m (a + 1) := by
  ext i j
  simp only [squareKernel, productKernel, shiftedHilbert_entry,
    Matrix.hadamard_apply, Matrix.sub_apply]
  have h0 : (i.val : ℝ) + (j.val : ℝ) + a ≠ 0 := by positivity
  have h1 : (i.val : ℝ) + (j.val : ℝ) + (a + 1) ≠ 0 := by positivity
  field_simp [h0, h1] <;> ring

theorem product_square_gap_posDef (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (squareKernel m a - productKernel m a).PosDef := by
  rw [product_square_gap_identity m a ha]
  exact (squareKernel_posDef m a ha).hadamard
    (shiftedHilbert_posDef m (a + 1) (by linarith))

/-- Exact positive remainder: the central cube lies below the adjacent
Cauchy-product difference, including for signed coefficient vectors. -/
theorem upper_remainder_identity (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (1 / 2 : ℝ) • (productKernel m a - productKernel m (a + 1)) -
        cubeKernel m (a + 1) =
      (shiftedHilbert m a ⊙ cubeKernel m (a + 1)) ⊙
        shiftedHilbert m (a + 2) := by
  ext i j
  simp only [cubeKernel, squareKernel, productKernel, shiftedHilbert_entry,
    Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h0 : (i.val : ℝ) + (j.val : ℝ) + a ≠ 0 := by positivity
  have h1 : (i.val : ℝ) + (j.val : ℝ) + (a + 1) ≠ 0 := by positivity
  have h2 : (i.val : ℝ) + (j.val : ℝ) + (a + 2) ≠ 0 := by positivity
  have h2' : (i.val : ℝ) + (j.val : ℝ) + (a + 1 + 1) ≠ 0 := by positivity
  field_simp [h0, h1, h2, h2'] <;> ring

theorem upper_remainder_posDef (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ((1 / 2 : ℝ) • (productKernel m a - productKernel m (a + 1)) -
      cubeKernel m (a + 1)).PosDef := by
  rw [upper_remainder_identity m a ha]
  exact ((shiftedHilbert_posDef m a ha).hadamard
    (cubeKernel_posDef m (a + 1) (by linarith))).hadamard
      (shiftedHilbert_posDef m (a + 2) (by linarith))

/-- Finite telescoping comparison; no infinite-sum interchange is used. -/
theorem finite_upper_comparison (m N : ℕ) (a : ℝ) (ha : 0 < a) :
    ((1 / 2 : ℝ) • (productKernel m a - productKernel m (a + (N : ℝ))) -
      (∑ r ∈ Finset.range N, cubeKernel m (a + (r : ℝ) + 1))).PosSemidef := by
  induction N with
  | zero =>
      simpa using
        (Matrix.PosSemidef.zero : (0 : Matrix (Fin m) (Fin m) ℝ).PosSemidef)
  | succ N ih =>
      have hpos : 0 < a + (N : ℝ) :=
        add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N)
      have he :
          (1 / 2 : ℝ) • (productKernel m a -
              productKernel m (a + ((N + 1 : ℕ) : ℝ))) -
              (∑ r ∈ Finset.range (N + 1), cubeKernel m (a + (r : ℝ) + 1)) =
            ((1 / 2 : ℝ) • (productKernel m a -
                productKernel m (a + (N : ℝ))) -
              (∑ r ∈ Finset.range N, cubeKernel m (a + (r : ℝ) + 1))) +
            ((1 / 2 : ℝ) • (productKernel m (a + (N : ℝ)) -
                productKernel m (a + (N : ℝ) + 1)) -
              cubeKernel m (a + (N : ℝ) + 1)) := by
        simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
          add_assoc, smul_sub]
        abel
      rw [he]
      exact ih.add (upper_remainder_posDef m (a + (N : ℝ)) hpos).posSemidef

end AttackOnZeta.Zeta3ShiftedComparisonEdge
