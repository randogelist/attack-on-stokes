import Mathlib

/-! A determinant bound from two invertible systems of sampling rows.
The pairing is bilinear over ℂ, so the second inverse is transposed. -/
noncomputable section
namespace UniformOddZeta.Sampling
open Matrix

private theorem product_bound {ι : Type*} (s : Finset ι) (f : ι → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖∏ i ∈ s, f i‖ ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, norm_mul, show (insert i s).card = s.card + 1 by simp [hi],
      pow_succ']
    exact mul_le_mul (hf i) ih (norm_nonneg _) hB

private theorem norm_sign (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem norm_det_le_of_entries {k : ℕ} (D : Matrix (Fin k) (Fin k) ℂ) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i j, ‖D i j‖ ≤ B) :
    ‖D.det‖ ≤ (k.factorial : ℝ) * B ^ k := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [norm_mul, norm_sign, one_mul]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        product_bound Finset.univ (fun i => D (σ i) i) B hB (fun i => h (σ i) i)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]

theorem sample_det_bound {k : ℕ} (A P Q : Matrix (Fin k) (Fin k) ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hP : P.det ≠ 0) (hQ : Q.det ≠ 0)
    (h : ∀ i j, ‖(P⁻¹ i) ⬝ᵥ (A *ᵥ (Q⁻¹ j))‖ ≤ B) :
    ‖A.det‖ ≤ (k.factorial : ℝ) * B ^ k * ‖P.det‖ * ‖Q.det‖ := by
  let D := P⁻¹ * (A * (Q⁻¹)ᵀ)
  have hD : ∀ i j, ‖D i j‖ ≤ B := by
    intro i j
    exact h i j
  have hp : P.det * (P⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
      Matrix.det_one]
  have hq : Q.det * (Q⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ),
      Matrix.det_one]
  have hd : D.det * P.det * Q.det = A.det := by
    unfold D
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc
      _ = A.det * (P.det * (P⁻¹).det) * (Q.det * (Q⁻¹).det) := by ring
      _ = _ := by rw [hp, hq, mul_one, mul_one]
  rw [← hd, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_det_le_of_entries D B hB hD) (norm_nonneg _))
    (norm_nonneg _)

end UniformOddZeta.Sampling
