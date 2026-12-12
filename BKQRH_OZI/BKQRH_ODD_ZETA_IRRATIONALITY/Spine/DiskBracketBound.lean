import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskFinite

/-!
# A uniform bound for the raw derivatives of the Euler–Maclaurin bracket

For orders at most twelve the affine product recurrence gives a common
bound for all the rising-factorial derivatives. The pole term is controlled
separately by the distance to 1.
-/

noncomputable section
namespace BKQ

private theorem riseD_bound (a : ℂ) (ha : ‖a‖ ≤ 15) (r n : ℕ)
    (hr : r ≤ 11) (hn : n < 13) : ‖emRiseD a r n‖ ≤ 40 ^ r := by
  induction r generalizing n with
  | zero =>
    by_cases h : n = 0 <;> simp [emRiseD, h]
  | succ r ih =>
    have hr' : (r : ℝ) ≤ 10 := by exact_mod_cast (show r ≤ 10 by omega)
    have hx : ‖a + (r : ℂ)‖ ≤ 25 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      linarith only [ha, hr']
    have hy : ‖(n : ℂ)‖ ≤ 12 := by
      rw [Complex.norm_natCast]
      exact_mod_cast (show n ≤ 12 by omega)
    have h0 : ‖emRiseD a r n‖ ≤ 40 ^ r := by apply ih <;> omega
    have h1 : ‖emRiseD a r (n - 1)‖ ≤ 40 ^ r := by apply ih <;> omega
    rw [emRiseD, pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul hx h0 (norm_nonneg _) (by norm_num))
      (mul_le_mul hy h1 (norm_nonneg _) (by norm_num))).trans ?_
    linarith only [show (0 : ℝ) ≤ 40 ^ r by positivity]

private def riseMajorant (j : ℕ) : ℝ :=
  |(emEven j : ℝ)| * 40 ^ (2*j-1) / (((2*j).factorial : ℝ) * 16 ^ (2*j-1))

private theorem correctionD_sum_bound (a : ℂ) (ha : ‖a‖ ≤ 15) (n : ℕ) (hn : n < 13) :
    ‖∑ j ∈ Finset.Icc 1 6, (emEven j : ℂ) * emRiseD a (2*j-1) n /
      (((2*j).factorial : ℂ) * 16 ^ (2*j-1))‖ ≤ 1 := by
  have hsum : (∑ j ∈ Finset.Icc 1 6, riseMajorant j) ≤ 1 := by
    rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]
    norm_num [Finset.sum_insert, riseMajorant, emEven, Nat.factorial]
  refine (norm_sum_le _ _).trans (le_trans ?_ hsum)
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := (Finset.mem_Icc.mp hj).2
  simp only [riseMajorant, norm_div, norm_mul, norm_pow,
    Complex.norm_ratCast, Complex.norm_natCast, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (riseD_bound a ha (2*j-1) n (by omega) hn) (abs_nonneg _)

private theorem poleD_bound (a : ℂ) (hd : 12 ≤ ‖a - 1‖) (n : ℕ) (hn : n < 13) :
    ‖16 * (-1 : ℂ)^n * (n.factorial : ℂ) / (a - 1)^(n+1)‖ ≤ 2 := by
  have hn' : (n : ℝ) ≤ 12 := by exact_mod_cast (show n ≤ 12 by omega)
  have hf : (n.factorial : ℝ) ≤ (12 : ℝ) ^ n := by
    have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hn' n)
  have hpos : 0 < ‖a - 1‖ := by linarith only [hd]
  have hp := pow_pos hpos (n + 1)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_natCast, Complex.norm_ofNat]
  apply (div_le_iff₀ hp).mpr
  calc
    16 * (n.factorial : ℝ) ≤ 16 * (12 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    _ ≤ 2 * (12 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      linarith only [show (0 : ℝ) ≤ 12 ^ n by positivity]
    _ ≤ 2 * ‖a - 1‖ ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hd _) (by norm_num)

theorem emBracketD_bound (a : ℂ) (ha : ‖a‖ ≤ 15) (hd : 12 ≤ ‖a - 1‖)
    (n : ℕ) (hn : n < 13) : ‖emBracketD a n‖ ≤ 4 := by
  have hh : ‖(if n = 0 then (1 / 2 : ℂ) else 0)‖ ≤ 1 := by
    by_cases h : n = 0
    · rw [if_pos h, norm_div, norm_one, Complex.norm_two]
      norm_num
    · rw [if_neg h, norm_zero]
      exact zero_le_one
  unfold emBracketD
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hh (poleD_bound a hd n hn)))
    (correctionD_sum_bound a ha n hn)).trans ?_
  norm_num

end BKQ
end
