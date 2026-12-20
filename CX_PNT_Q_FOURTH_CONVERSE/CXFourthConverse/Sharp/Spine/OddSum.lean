import Mathlib

/-!
Group the even powers in Chebyshev's sum into a single value of psi.
The odd powers of exponent at least seven have a common upper bound.
-/

set_option autoImplicit false

open Finset

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

private theorem split_power_sum (f : ℕ → ℝ) (R : ℕ) :
    (∑ i ∈ Icc 1 (2 * R + 1), f i) =
      f 1 + (∑ j ∈ Icc 1 R, f (2 * j)) + ∑ j ∈ Icc 1 R, f (2 * j + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    change (∑ i ∈ Icc 1 (2 * (R + 1) + 1), f i) =
      f 1 + (∑ j ∈ Icc 1 (R + 1), f (2 * j)) + ∑ j ∈ Icc 1 (R + 1), f (2 * j + 1)
    rw [show 2 * (R + 1) + 1 = 2 * R + 1 + 1 + 1 by omega,
      sum_Icc_succ_top (show 1 ≤ 2 * R + 1 + 1 + 1 by omega) f,
      sum_Icc_succ_top (show 1 ≤ 2 * R + 1 + 1 by omega) f, ih,
      sum_Icc_succ_top (show 1 ≤ R + 1 by omega) (fun j => f (2 * j)),
      sum_Icc_succ_top (show 1 ≤ R + 1 by omega) (fun j => f (2 * j + 1))]
    change f 1 + (∑ j ∈ Icc 1 R, f (2 * j)) + (∑ j ∈ Icc 1 R, f (2 * j + 1)) +
        f (2 * R + 1 + 1) + f (2 * R + 1 + 1 + 1) =
      f 1 + ((∑ j ∈ Icc 1 R, f (2 * j)) + f (2 * (R + 1))) +
        ((∑ j ∈ Icc 1 R, f (2 * j + 1)) + f (2 * (R + 1) + 1))
    rw [show 2 * (R + 1) = 2 * R + 1 + 1 by omega]
    ring

private theorem after_two_bound (f : ℕ → ℝ) (R : ℕ) (hR : 2 ≤ R)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ j : ℕ, 3 ≤ j → f j ≤ c) :
    (∑ j ∈ Icc 1 R, f j) ≤ f 1 + f 2 + (R : ℝ) * c := by
  induction R, hR using Nat.le_induction with
  | base =>
    change (∑ j ∈ Icc 1 (1 + 1), f j) ≤ _
    rw [sum_Icc_succ_top (show (1 : ℕ) ≤ 1 + 1 by decide) f, Icc_self, sum_singleton]
    exact le_add_of_nonneg_right (by positivity)
  | succ R hR ih =>
    change (∑ j ∈ Icc 1 (R + 1), f j) ≤ f 1 + f 2 + ((R + 1 : ℕ) : ℝ) * c
    rw [sum_Icc_succ_top (show 1 ≤ R + 1 by omega) f, Nat.cast_add, Nat.cast_one]
    linarith only [ih, hf (R + 1) (by omega)]

private theorem theta_power_bound {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hle : y ≤ x ^ 4) (n : ℕ) (d : ℝ) (hd : 0 < d) (hn : d ≤ (n : ℝ)) :
    Chebyshev.theta (y ^ (1 / (n : ℝ))) ≤ (7/5 : ℝ) * x ^ (4 / d) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have h4 : Real.log 4 ≤ (7/5 : ℝ) := by
    have hl := Real.log_pow (2 : ℝ) 2
    norm_num at hl
    linarith only [hl, Real.log_two_lt_d9]
  have hpow : y ^ (1 / (n : ℝ)) ≤ x ^ (4 / d) := by
    calc
      _ ≤ (x ^ (4 : ℕ)) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow hy hle (by positivity)
      _ = x ^ (4 / (n : ℝ)) := by
        rw [← Real.rpow_natCast_mul hx0]
        norm_num [div_eq_mul_inv]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx
        (div_le_div_of_nonneg_left (by norm_num) hd hn)
  exact (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hy _)).trans
    (mul_le_mul h4 hpow (Real.rpow_nonneg hy _) (by norm_num))

/-- Peel off all even exponents, then isolate the odd exponents three and five. -/
theorem odd_sum (x y : ℝ) (hx : 32 ≤ x) (hy : 0 ≤ y) (hle : y ≤ x^4) :
    Chebyshev.psi y - Chebyshev.theta y ≤ Chebyshev.psi (Real.sqrt y) +
      (7/5 : ℝ) * (x^(4/3 : ℝ) + x^(4/5 : ℝ) +
        (2 * Real.log x / Real.log 2) * x^(4/7 : ℝ)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hsmall : y < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two hsmall, Chebyshev.theta_eq_zero_of_lt_two hsmall,
      sub_zero]
    exact add_nonneg (Chebyshev.psi_nonneg _) (by positivity)
  let B := 2 * Real.log x / Real.log 2
  let R : ℕ := ⌊B⌋₊
  have hB : 2 ≤ B := by
    unfold B
    rw [le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by norm_num)
  have hR : 2 ≤ R := by
    apply Nat.le_floor
    simpa using hB
  have hRB : (R : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hlog : Real.log y ≤ 4 * Real.log x := by
    have h := Real.log_le_log (show 0 < y by linarith) hle
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hyN : ⌊Real.log y / Real.log 2⌋₊ ≤ 2 * R + 1 := by
    have hratio : Real.log y / Real.log 2 ≤ 2 * B := by
      unfold B
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hl2.le
    have hlt : B < (R : ℝ) + 1 := Nat.lt_floor_add_one B
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt' (Nat.succ_ne_zero (2 * R + 1))).mpr
    push_cast
    linarith only [hratio, hlt]
  have hsN : ⌊Real.log (Real.sqrt y) / Real.log 2⌋₊ ≤ R := by
    apply Nat.floor_le_floor
    change Real.log (Real.sqrt y) / Real.log 2 ≤ 2 * Real.log x / Real.log 2
    rw [Real.log_sqrt hy]
    exact div_le_div_of_nonneg_right (by linarith) hl2.le
  let f : ℕ → ℝ := fun n => Chebyshev.theta (y ^ (1 / (n : ℝ)))
  let oddTerm : ℕ → ℝ := fun j => f (2 * j + 1)
  have heven : (∑ j ∈ Icc 1 R, f (2 * j)) = Chebyshev.psi (Real.sqrt y) := by
    rw [Chebyshev.psi_eq_sum_theta' (Real.sqrt_nonneg y) hsN]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy]
    push_cast
    rw [show (1 : ℝ) / (2 * (j : ℝ)) = 1 / 2 * (1 / (j : ℝ)) by
      simp only [one_div, mul_inv_rev] <;> ring]
  have hsplit : Chebyshev.psi y - Chebyshev.theta y =
      Chebyshev.psi (Real.sqrt y) + ∑ j ∈ Icc 1 R, oddTerm j := by
    rw [Chebyshev.psi_eq_sum_theta' hy hyN]
    change (∑ i ∈ Icc 1 (2 * R + 1), f i) - Chebyshev.theta y = _
    have hfirst : f 1 = Chebyshev.theta y := by simp [f]
    rw [split_power_sum, heven, hfirst]
    unfold oddTerm
    ring
  have hthree : oddTerm 1 ≤ (7/5 : ℝ) * x ^ (4/3 : ℝ) :=
    theta_power_bound hx1 hy hle (2 * 1 + 1) 3 (by norm_num) (by norm_num)
  have hfive : oddTerm 2 ≤ (7/5 : ℝ) * x ^ (4/5 : ℝ) :=
    theta_power_bound hx1 hy hle (2 * 2 + 1) 5 (by norm_num) (by norm_num)
  have hseven : ∀ j : ℕ, 3 ≤ j → oddTerm j ≤ (7/5 : ℝ) * x ^ (4/7 : ℝ) := by
    intro j hj
    apply theta_power_bound hx1 hy hle (2 * j + 1) 7 (by norm_num)
    exact_mod_cast (show 7 ≤ 2 * j + 1 by omega)
  have hc : 0 ≤ (7/5 : ℝ) * x ^ (4/7 : ℝ) := by positivity
  have hscale := mul_le_mul_of_nonneg_right hRB hc
  unfold B at hscale
  rw [hsplit]
  refine add_le_add le_rfl ((after_two_bound oddTerm R hR hc hseven).trans ?_)
  linarith only [hthree, hfive, hscale]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
