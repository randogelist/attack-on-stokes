import Mathlib

/-!
For the counting-measure Fourier transform the energy on the frequency
side carries one factor D. Using Fourier inversion at -x recovers that
factor without a choice of normalization for square roots.
-/

set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset
open scoped ComplexConjugate

variable {D : ℕ} [NeZero D]

private theorem conjugate_negative_char (z : ZMod D) :
    conj (ZMod.stdAddChar (-z)) = ZMod.stdAddChar z := by
  have hn : ‖ZMod.stdAddChar (-z)‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [← Complex.inv_eq_conj hn, AddChar.map_neg_eq_inv, inv_inv]

private theorem conjugate_dft (f : ZMod D → ℂ) (k : ZMod D) :
    conj (ZMod.dft f k) = ∑ x, ZMod.stdAddChar (x * k) * conj (f x) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, conjugate_negative_char]

/-- Parseval for the unnormalized discrete Fourier transform. -/
theorem dft_energy (f : ZMod D → ℂ) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (D : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.sq_norm, ← Complex.mul_conj]
  calc
    _ = ∑ x : ZMod D, ∑ k : ZMod D,
          ZMod.stdAddChar (x * k) * ZMod.dft f k * conj (f x) := by
      simp_rw [conjugate_dft, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    _ = ∑ x, ZMod.dft (ZMod.dft f) (-x) * conj (f x) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [← Finset.sum_mul, ZMod.dft_apply (ZMod.dft f) (-x)]
      apply congrArg (fun z : ℂ => z * conj (f x))
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [mul_neg, neg_neg, smul_eq_mul, mul_comm x k]
    _ = _ := by
      simp only [ZMod.dft_dft, neg_neg, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Pointwise Fourier control yields an L¹ estimate in terms of prefix energy. -/
theorem l1_sq_le_of_dft (g p : ZMod D → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ k, ‖ZMod.dft g k‖ ≤ L * ‖ZMod.dft p k‖) :
    (∑ x, ‖g x‖) ^ 2 ≤ L ^ 2 * (D : ℝ) * ∑ x, ‖p x‖ ^ 2 := by
  calc
    _ ≤ (D : ℝ) * ∑ x, ‖g x‖ ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ,
        ZMod.card] using
        (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod D))
          (fun _ => (1 : ℝ)) (fun x => ‖g x‖))
    _ = ∑ k, ‖ZMod.dft g k‖ ^ 2 := (dft_energy g).symm
    _ ≤ L ^ 2 * ∑ k, ‖ZMod.dft p k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro k _
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mpr (h k)
    _ = _ := by rw [dft_energy p, mul_assoc]

end CollatzRS20
