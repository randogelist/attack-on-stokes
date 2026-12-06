import OddZetaConditional.Zeta3CauchyPositivity

/-!
# Finite positive remainder identities for the zeta-three moment comparison

The two cube/square identities below express each remainder as a sum of
positive Hadamard products. They are the finite steps needed before taking
scalar telescoping limits in the integral-free all-order error proof.

The parameter `m` is the matrix dimension. For determinant order `n`, the
unshifted comparison uses `m = n + 1`; the upper comparison uses `m = n`.

This module assumes no moment enclosure, cofinal arithmetic certificate,
irrationality theorem, or research axiom. Its source is prepared for the
assigned native worker; no successful result for this new module is claimed.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3CauchyComparison

open Zeta3CauchyPositivity
open scoped BigOperators Matrix

private theorem shiftedHilbert_entry (m : ℕ) (a : ℝ) (i j : Fin m) :
    shiftedHilbert m a i j =
      1 / ((i.val : ℝ) + (j.val : ℝ) + a) := rfl

/-- Entrywise square of the positive shifted Cauchy matrix. -/
def squareKernel (m : ℕ) (a : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  shiftedHilbert m a ⊙ shiftedHilbert m a

/-- Entrywise cube of the same matrix. -/
def cubeKernel (m : ℕ) (a : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  squareKernel m a ⊙ shiftedHilbert m a

/-- The rational beta comparison matrix, interpreted over the reals. -/
def betaMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (shiftedHilbert m 1 ⊙ shiftedHilbert m 2)

theorem squareKernel_apply (m : ℕ) (a : ℝ) (i j : Fin m) :
    squareKernel m a i j =
      1 / (((i.val : ℝ) + (j.val : ℝ) + a) ^ 2) := by
  simp only [squareKernel, shiftedHilbert_entry, Matrix.hadamard_apply,
    one_div, ← inv_pow]
  ring

theorem cubeKernel_apply (m : ℕ) (a : ℝ) (i j : Fin m) :
    cubeKernel m a i j =
      1 / (((i.val : ℝ) + (j.val : ℝ) + a) ^ 3) := by
  simp only [cubeKernel, squareKernel, shiftedHilbert_entry,
    Matrix.hadamard_apply, one_div, ← inv_pow]
  ring

theorem betaMatrix_apply (m : ℕ) (i j : Fin m) :
    betaMatrix m i j =
      1 / (2 * ((i.val : ℝ) + (j.val : ℝ) + 1) *
        ((i.val : ℝ) + (j.val : ℝ) + 2)) := by
  simp only [betaMatrix, shiftedHilbert_entry, Matrix.hadamard_apply,
    Matrix.smul_apply, smul_eq_mul, one_div, mul_inv_rev]
  ring

theorem squareKernel_posDef (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (squareKernel m a).PosDef := by
  exact (shiftedHilbert_posDef m a ha).hadamard
    (shiftedHilbert_posDef m a ha)

theorem cubeKernel_posDef (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (cubeKernel m a).PosDef := by
  exact (squareKernel_posDef m a ha).hadamard
    (shiftedHilbert_posDef m a ha)

theorem betaMatrix_posDef (m : ℕ) : (betaMatrix m).PosDef := by
  exact ((shiftedHilbert_posDef m 1 (by norm_num)).hadamard
    (shiftedHilbert_posDef m 2 (by norm_num))).smul
      (by norm_num : (0 : ℝ) < 1 / 2)

/-- The exact positive remainder behind the lower moment comparison. -/
theorem lower_remainder_identity (m : ℕ) (a : ℝ) (ha : 0 < a) :
    cubeKernel m a -
        (1 / 2 : ℝ) • (squareKernel m a - squareKernel m (a + 1)) =
      (3 / 2 : ℝ) • (squareKernel m a ⊙ squareKernel m (a + 1)) +
        cubeKernel m a ⊙ squareKernel m (a + 1) := by
  ext i j
  simp only [cubeKernel, squareKernel, shiftedHilbert_entry,
    Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h0 : (i.val : ℝ) + (j.val : ℝ) + a ≠ 0 := by positivity
  have h1 : (i.val : ℝ) + (j.val : ℝ) + (a + 1) ≠ 0 := by positivity
  field_simp [h0, h1] <;> ring

/-- The exact positive remainder behind the shifted upper comparison. -/
theorem upper_remainder_identity (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (1 / 2 : ℝ) • (squareKernel m a - squareKernel m (a + 1)) -
        cubeKernel m (a + 1) =
      (3 / 2 : ℝ) • (shiftedHilbert m a ⊙ cubeKernel m (a + 1)) +
        (1 / 2 : ℝ) • (squareKernel m a ⊙ cubeKernel m (a + 1)) := by
  ext i j
  simp only [cubeKernel, squareKernel, shiftedHilbert_entry,
    Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h0 : (i.val : ℝ) + (j.val : ℝ) + a ≠ 0 := by positivity
  have h1 : (i.val : ℝ) + (j.val : ℝ) + (a + 1) ≠ 0 := by positivity
  field_simp [h0, h1] <;> ring

theorem lower_remainder_posDef (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (cubeKernel m a -
      (1 / 2 : ℝ) • (squareKernel m a - squareKernel m (a + 1))).PosDef := by
  have ha1 : 0 < a + 1 := by linarith
  rw [lower_remainder_identity m a ha]
  exact (((squareKernel_posDef m a ha).hadamard
      (squareKernel_posDef m (a + 1) ha1)).smul
        (by norm_num : (0 : ℝ) < 3 / 2)).add
    ((cubeKernel_posDef m a ha).hadamard
      (squareKernel_posDef m (a + 1) ha1))

theorem upper_remainder_posDef (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ((1 / 2 : ℝ) • (squareKernel m a - squareKernel m (a + 1)) -
      cubeKernel m (a + 1)).PosDef := by
  have ha1 : 0 < a + 1 := by linarith
  rw [upper_remainder_identity m a ha]
  exact (((shiftedHilbert_posDef m a ha).hadamard
      (cubeKernel_posDef m (a + 1) ha1)).smul
        (by norm_num : (0 : ℝ) < 3 / 2)).add
    (((squareKernel_posDef m a ha).hadamard
      (cubeKernel_posDef m (a + 1) ha1)).smul
        (by norm_num : (0 : ℝ) < 1 / 2))

/-- A fixed positive gap makes the lower limiting comparison strict. -/
theorem lower_beta_gap_identity (m : ℕ) :
    (1 / 2 : ℝ) • squareKernel m 1 - betaMatrix m =
      (1 / 2 : ℝ) • (squareKernel m 1 ⊙ shiftedHilbert m 2) := by
  ext i j
  simp only [betaMatrix, squareKernel, shiftedHilbert_entry,
    Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (i.val : ℝ) + (j.val : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i.val : ℝ) + (j.val : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2] <;> ring

/-- The corresponding fixed positive gap for the shifted upper comparison. -/
theorem upper_beta_gap_identity (m : ℕ) :
    betaMatrix m - (1 / 2 : ℝ) • squareKernel m 2 =
      (1 / 2 : ℝ) • (shiftedHilbert m 1 ⊙ squareKernel m 2) := by
  ext i j
  simp only [betaMatrix, squareKernel, shiftedHilbert_entry,
    Matrix.hadamard_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (i.val : ℝ) + (j.val : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i.val : ℝ) + (j.val : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2] <;> ring

theorem lower_beta_gap_posDef (m : ℕ) :
    ((1 / 2 : ℝ) • squareKernel m 1 - betaMatrix m).PosDef := by
  rw [lower_beta_gap_identity]
  exact ((squareKernel_posDef m 1 (by norm_num)).hadamard
    (shiftedHilbert_posDef m 2 (by norm_num))).smul
      (by norm_num : (0 : ℝ) < 1 / 2)

theorem upper_beta_gap_posDef (m : ℕ) :
    (betaMatrix m - (1 / 2 : ℝ) • squareKernel m 2).PosDef := by
  rw [upper_beta_gap_identity]
  exact ((shiftedHilbert_posDef m 1 (by norm_num)).hadamard
    (squareKernel_posDef m 2 (by norm_num))).smul
      (by norm_num : (0 : ℝ) < 1 / 2)

/-- Finite telescoping lower comparison. Positivity is preserved before
any infinite-series or limiting argument is introduced. -/
theorem finite_lower_comparison (m N : ℕ) (a : ℝ) (ha : 0 < a) :
    ((∑ r ∈ Finset.range N, cubeKernel m (a + (r : ℝ))) -
      (1 / 2 : ℝ) • (squareKernel m a -
        squareKernel m (a + (N : ℝ)))).PosSemidef := by
  induction N with
  | zero =>
      simpa using
        (Matrix.PosSemidef.zero : (0 : Matrix (Fin m) (Fin m) ℝ).PosSemidef)
  | succ N ih =>
      have hpos : 0 < a + (N : ℝ) :=
        add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N)
      have he :
          (∑ r ∈ Finset.range (N + 1), cubeKernel m (a + (r : ℝ))) -
              (1 / 2 : ℝ) • (squareKernel m a -
                squareKernel m (a + ((N + 1 : ℕ) : ℝ))) =
            ((∑ r ∈ Finset.range N, cubeKernel m (a + (r : ℝ))) -
              (1 / 2 : ℝ) • (squareKernel m a -
                squareKernel m (a + (N : ℝ)))) +
            (cubeKernel m (a + (N : ℝ)) -
              (1 / 2 : ℝ) • (squareKernel m (a + (N : ℝ)) -
                squareKernel m (a + (N : ℝ) + 1))) := by
        simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
          add_assoc, smul_sub]
        abel
      rw [he]
      exact ih.add (lower_remainder_posDef m (a + (N : ℝ)) hpos).posSemidef

/-- Finite telescoping upper comparison for the once-shifted cubes. -/
theorem finite_upper_comparison (m N : ℕ) (a : ℝ) (ha : 0 < a) :
    ((1 / 2 : ℝ) • (squareKernel m a - squareKernel m (a + (N : ℝ))) -
      (∑ r ∈ Finset.range N, cubeKernel m (a + (r : ℝ) + 1))).PosSemidef := by
  induction N with
  | zero =>
      simpa using
        (Matrix.PosSemidef.zero : (0 : Matrix (Fin m) (Fin m) ℝ).PosSemidef)
  | succ N ih =>
      have hpos : 0 < a + (N : ℝ) :=
        add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N)
      have he :
          (1 / 2 : ℝ) • (squareKernel m a -
              squareKernel m (a + ((N + 1 : ℕ) : ℝ))) -
              (∑ r ∈ Finset.range (N + 1), cubeKernel m (a + (r : ℝ) + 1)) =
            ((1 / 2 : ℝ) • (squareKernel m a -
                squareKernel m (a + (N : ℝ))) -
              (∑ r ∈ Finset.range N, cubeKernel m (a + (r : ℝ) + 1))) +
            ((1 / 2 : ℝ) • (squareKernel m (a + (N : ℝ)) -
                squareKernel m (a + (N : ℝ) + 1)) -
              cubeKernel m (a + (N : ℝ) + 1)) := by
        simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
          add_assoc, smul_sub]
        abel
      rw [he]
      exact ih.add (upper_remainder_posDef m (a + (N : ℝ)) hpos).posSemidef

end AttackOnZeta.Zeta3CauchyComparison
