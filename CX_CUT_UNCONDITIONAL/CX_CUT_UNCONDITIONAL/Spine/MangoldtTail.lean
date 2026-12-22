import CX_CUT_UNCONDITIONAL.Spine.MangoldtFactorial

/-! Explicit bounds for the weighted Mangoldt sum and the prime tail. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open Finset ArithmeticFunction

/-- Two logarithmic tangents give the usual integral bounds by induction. -/
private theorem log_factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - n + 1 ≤ Real.log (n.factorial : ℝ) ∧
      Real.log (n.factorial : ℝ) ≤
        (n : ℝ) * Real.log (n : ℝ) - n + 1 + Real.log (n : ℝ) := by
  refine Nat.le_induction ?_ ?_ n hn
  · norm_num
  · intro j hj ih
    have hu : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hv : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have ha := Real.log_le_sub_one_of_pos (div_pos hv hu)
    have hb := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hv.ne' hu.ne'] at ha
    rw [Real.log_div hu.ne' hv.ne'] at hb
    have h₁ := mul_le_mul_of_nonneg_right ha hu.le
    have h₂ := mul_le_mul_of_nonneg_right hb hv.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hu.ne'] at h₁
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hv.ne'] at h₂
    have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one,
      Real.log_mul hv.ne' hf]
    constructor
    · linarith only [ih.1, h₁]
    · linarith only [ih.2, h₂]

private theorem weighted_floor_bounds (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * (∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) ∧
    (n : ℝ) * (∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) ≤
      Real.log (n.factorial : ℝ) + 7/5 * (n : ℝ) := by
  rw [log_factorial_mangoldt n n le_rfl, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum ?_
    intro d hd
    have pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hd).1
    have lo : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
      exact (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
    calc
      _ ≤ ((n : ℝ) / d) * Λ d := mul_le_mul_of_nonneg_right lo vonMangoldt_nonneg
      _ = _ := by ring
  · refine le_trans ?_ (add_le_add le_rfl (mangoldt_sum_bound n))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro d hd
    have h := (Finset.mem_Ioc.mp hd).1
    have pos : (0 : ℝ) < d := Nat.cast_pos.mpr h
    have hi : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
      apply (div_le_iff₀ pos).mpr
      rw [add_mul, one_mul]
      have hh : n ≤ n / d * d + d := by
        rw [Nat.mul_comm, Nat.add_comm]
        exact (Nat.mod_add_div n d).symm.le.trans (Nat.add_le_add_right (Nat.mod_lt n h).le _)
      exact_mod_cast hh
    calc
      _ = ((n : ℝ) / d) * Λ d := by ring
      _ ≤ (((n / d : ℕ) : ℝ) + 1) * Λ d := mul_le_mul_of_nonneg_right hi vonMangoldt_nonneg
      _ = _ := by ring

theorem mangoldt_log_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  linarith only [(log_factorial_bounds n hn).1, (weighted_floor_bounds n).1]

theorem mangoldt_log_upper (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) ≤ Real.log (n : ℝ) + 7/5 := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ pos
  linarith only [(log_factorial_bounds n hn).2, (weighted_floor_bounds n).2,
    Real.log_le_sub_one_of_pos pos]

theorem mangoldt_log_upper_100 (n : ℕ) (hn : 100 ≤ n) :
    (∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) ≤ Real.log (n : ℝ) + 1/2 := by
  have lo : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n := by linarith only [lo]
  have tangent := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 2^6 by positivity)
  rw [Real.log_div pos.ne' (by norm_num), Real.log_pow] at tangent
  push_cast at tangent
  have small : 1 + Real.log (n : ℝ) ≤ (n : ℝ) / 10 := by
    linarith only [tangent, lo, Real.log_two_lt_d9]
  apply le_of_mul_le_mul_left _ pos
  linarith only [(log_factorial_bounds n (by omega)).2, (weighted_floor_bounds n).2, small]

theorem mangoldt_log_tail (k n : ℕ) (hk : 100 ≤ k) (hkn : k ≤ n) :
    (∑ d ∈ Ioc k n, Λ d / (d : ℝ)) ≤
      Real.log (n : ℝ) - Real.log (k : ℝ) + 3/2 := by
  have h := mangoldt_log_upper_100 n (hk.trans hkn)
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le k) hkn] at h
  linarith only [h, mangoldt_log_lower k (by omega)]

theorem prime_log_tail (k n : ℕ) (hk : 100 ≤ k) (hkn : k ≤ n) :
    (∑ p ∈ Ioc k n, if p.Prime then Real.log (p : ℝ) / (p : ℝ) else 0) ≤
      Real.log (n : ℝ) - Real.log (k : ℝ) + 3/2 := by
  refine le_trans ?_ (mangoldt_log_tail k n hk hkn)
  refine Finset.sum_le_sum ?_
  intro p _
  by_cases hp : p.Prime
  · rw [if_pos hp, vonMangoldt_apply_prime hp]
  · rw [if_neg hp]
    exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)

end CutConstruction
end
