import CollatzUniformPrefixBound.Spine.Block

/-!
For a prefix of at most 1.59q bits, counts above .8q are rare even
before imposing the offset tests. The exponential moment at 251/250
applies simultaneously to the two independent word blocks.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem count_mark (b q ℓ : ℕ) :
    (if 4*q < 5*b then (1:ℝ)/2^ℓ else 0) ≤
      ((251/250:ℝ)^b / 2^ℓ) * Real.exp (-(4 * (q:ℝ) / 1255)) := by
  by_cases hb : 4*q < 5*b
  · have hlo : (1:ℝ)/251 ≤ Real.log (251/250) := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (251/250:ℝ)⁻¹)
      rw [Real.log_inv, show (251/250:ℝ)⁻¹ = 250/251 by norm_num] at hh
      linarith only [hh]
    have hb' : (4:ℝ) * q < 5 * b := by exact_mod_cast hb
    have hh := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    rw [if_pos hb, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 251/250),
      ← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
    linarith only [hb',hh]
  · rw [if_neg hb]
    positivity

private theorem count_moment (n h : ℕ) (x y : ℝ) :
    (∑ u : Word n, ∑ v : Word h, (x^(wt u + wt v) / 2^(n+h)) * y) =
      ((1+x)/2)^(n+h) * y := by
  have he : (∑ u : Word n, ∑ v : Word h, x^(wt u + wt v)) = (1+x)^(n+h) := by
    simp only [pow_add, ← mul_sum, ← sum_mul, weight_moment]
  simp only [← sum_mul, ← sum_div, he, div_pow]

private theorem count_price {ℓ q : ℕ} {a : ℝ} (hlen : 100*ℓ ≤ 159*q)
    (hlarge : 1000000*a ≤ (q:ℝ)) :
    ((1+(251/250:ℝ))/2)^ℓ * Real.exp (-(4 * (q:ℝ) / 1255)) ≤
      Real.exp (-9*a/2) := by
  have hhi : Real.log (501/500) ≤ (1:ℝ)/500 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 501/500)]
  have hh := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)
  have hl : (100:ℝ)*ℓ ≤ 159*q := by exact_mod_cast hlen
  rw [show (1+(251/250:ℝ))/2 = 501/500 by norm_num,
    ← Real.exp_log (by norm_num : (0:ℝ) < 501/500),
    ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hh,hl,hlarge,(Nat.cast_nonneg q : (0:ℝ) ≤ q)]

theorem count_tail {n j q : ℕ} {a : ℝ} (hlen : 100*(n+2*j) ≤ 159*q)
    (hlarge : 1000000*a ≤ (q:ℝ)) :
    (∑ u : Word n, ∑ v : Word (2*j),
      if 4*q < 5*(wt u + wt v) then (1:ℝ)/2^(n+2*j) else 0) ≤ Real.exp (-9*a/2) := by
  refine le_trans (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    count_mark (wt u + wt v) q (n+2*j)) ?_
  rw [count_moment]
  exact count_price hlen hlarge

#print axioms count_tail
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
