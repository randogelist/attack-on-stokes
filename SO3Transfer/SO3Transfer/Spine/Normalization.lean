import Mathlib

/-!
# The diagonal dual map and the unnormalized Hecke operator

The source is the split torus. The dual target is SL₂(ℂ). At a split place
of norm p, the spherical sum uses p contributions from the upper triangular
representatives with first diagonal entry p, and one from the last coset.
The identification of these cosets with a local double coset is an arithmetic
input to the application. This file computes the sum and fixes the normalization.
-/

namespace SO3Transfer

set_option autoImplicit false

noncomputable section

open scoped MatrixGroups

private def torusParameter (z : ℂˣ) : SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero

private theorem torusParameter_matrix (z : ℂˣ) :
    (torusParameter z).1 = !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] :=
  Matrix.SpecialLinearGroup.diag2_coe' z.ne_zero

/-- Diagonal inclusion of the dual torus. -/
def dualMap : ℂˣ →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun := torusParameter
  map_one' := by
    refine Subtype.ext ?_
    change (torusParameter 1).1 = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [torusParameter_matrix, Matrix.one_fin_two, Units.val_one, inv_one]
  map_mul' z w := by
    refine Subtype.ext ?_
    change (torusParameter (z * w)).1 = (torusParameter z).1 * (torusParameter w).1
    rw [torusParameter_matrix, torusParameter_matrix, torusParameter_matrix,
      Matrix.mul_fin_two, Units.val_mul, mul_inv_rev]
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_comm]

theorem dualMap_matrix (z : ℂˣ) :
    (dualMap z : Matrix (Fin 2) (Fin 2) ℂ) = !![(z : ℂ), 0; 0, (z : ℂ)⁻¹] :=
  torusParameter_matrix z

theorem dualMap_injective : Function.Injective dualMap := by
  intro z w h
  apply Units.ext
  have he : (dualMap z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (dualMap w : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congrArg (fun s : SL(2, ℂ) => (s : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  rw [dualMap_matrix, dualMap_matrix] at he
  exact he

theorem dualMap_one : dualMap 1 = 1 :=
  map_one dualMap

theorem trace_dualMap (z : ℂˣ) :
    Matrix.trace (dualMap z : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) + (z : ℂ)⁻¹ := by
  rw [dualMap_matrix, Matrix.trace_fin_two_of]

theorem trace_identity :
    Matrix.trace ((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  norm_num [Matrix.trace_one]

theorem trace_negative_identity :
    Matrix.trace ((-1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = -2 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, trace_identity]

/-- Eigenvalue of the sum over right cosets, with the maximal compact of volume one. -/
def satakeValue (p : ℕ) (s : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℂ :=
  (Real.sqrt (p : ℝ) : ℂ) * Matrix.trace (s : Matrix (Fin 2) (Fin 2) ℂ)

/-- The value is independent of the representative of a Satake conjugacy class. -/
theorem satakeValue_conjugate (p : ℕ) (g s : SL(2, ℂ)) :
    satakeValue p (g * s * g⁻¹) = satakeValue p s := by
  unfold satakeValue
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

private theorem sqrt_cast_square (p : ℕ) :
    (Real.sqrt (p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]

theorem sqrt_cast_ne_zero (p : ℕ) (hp : 0 < p) :
    (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hs := sqrt_cast_square p
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  exact (Nat.cast_ne_zero.mpr hp.ne' : (p : ℂ) ≠ 0) hs.symm

/-- The two kinds of terms in normalized unramified induction. -/
def sphericalSum (p : ℕ) (z : ℂˣ) : ℂ :=
  (∑ _ : Fin p, (z : ℂ) / (Real.sqrt (p : ℝ) : ℂ)) +
    (Real.sqrt (p : ℝ) : ℂ) / (z : ℂ)

theorem sphericalSum_eq (p : ℕ) (hp : 0 < p) (z : ℂˣ) :
    sphericalSum p z = satakeValue p (dualMap z) := by
  rw [sphericalSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, satakeValue, trace_dualMap, ← sqrt_cast_square p, sq, mul_assoc,
    mul_div_cancel₀ _ (sqrt_cast_ne_zero p hp), mul_add, div_eq_mul_inv]

theorem trivial_source_value (p : ℕ) :
    satakeValue p (dualMap 1) = 2 * (Real.sqrt (p : ℝ) : ℂ) := by
  rw [dualMap_one, satakeValue, trace_identity, mul_comm]

theorem central_square (p : ℕ) (s : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hs : s = 1 ∨ s = -1) : (satakeValue p s / 2) ^ 2 = (p : ℂ) := by
  rw [← sqrt_cast_square p]
  rcases hs with rfl | rfl
  · rw [satakeValue, trace_identity]
    ring
  · rw [satakeValue, trace_negative_identity]
    ring

/-- For the trivial target representation all p+1 cosets contribute one. -/
theorem trivial_target_value (p : ℕ) (hp : 0 < p) :
    satakeValue p (dualMap (Units.mk0 (Real.sqrt (p : ℝ) : ℂ) (sqrt_cast_ne_zero p hp))) =
      (p : ℂ) + 1 := by
  rw [← sphericalSum_eq p hp, sphericalSum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Units.val_mk0, div_self (sqrt_cast_ne_zero p hp), mul_one]

theorem central_ne_degree (p : ℕ) (hp : 1 < p) (s : SL(2, ℂ)) (hs : s = 1 ∨ s = -1) :
    satakeValue p s ≠ (p : ℂ) + 1 := by
  intro he
  have h := central_square p s hs
  rw [he] at h
  have hp' : (p : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hp)
  apply (pow_ne_zero 2 (sub_ne_zero.mpr hp'))
  linear_combination 4 * h

end

end SO3Transfer
