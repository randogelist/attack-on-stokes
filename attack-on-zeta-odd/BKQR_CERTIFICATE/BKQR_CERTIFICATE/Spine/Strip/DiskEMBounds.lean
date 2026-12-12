import BKQR_CERTIFICATE.Spine.Strip.DiskEulerMaclaurin

/-!
# A uniform bound for the Euler–Maclaurin approximant

On the larger disk each of the fifteen initial terms has modulus at most
256. The factor multiplying the sixteenth term has modulus at most 3.
-/

noncomputable section
namespace BKQ.Certificate.Strip

private theorem emPower_bound (w : ℂ) (hr : -2 ≤ w.re)
    (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 16) : ‖emPower n w‖ ≤ 256 := by
  have hl' : (1 : ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n : ℝ) ≤ 16 := by exact_mod_cast hu
  rw [emPower, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (2 * Real.log (n : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hr])
        (Real.log_nonneg hl'))
    _ = (n : ℝ) * n := by
      rw [two_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hl')]
    _ ≤ 16 * (16 : ℝ) := mul_self_le_mul_self (Nat.cast_nonneg n) hu'
    _ = 256 := by norm_num

private theorem emRising_bound (w : ℂ) (hn : ‖w‖ ≤ 20)
    (r : ℕ) (hr : r ≤ 12) : ‖emRising w r‖ ≤ 32 ^ r := by
  rw [emRising, Complex.norm_prod]
  calc
    _ ≤ ∏ _l ∈ Finset.range r, (32 : ℝ) := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro l hl
      have hu : l ≤ 12 := (Finset.mem_range.mp hl).le.trans hr
      have hu' : (l : ℝ) ≤ 12 := by exact_mod_cast hu
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_natCast]
      linarith only [hn, hu']
    _ = _ := by simp

private def correctionMajorant (j : ℕ) : ℝ :=
  |(emEven j : ℝ)| * 32 ^ (2*j-1) / (((2*j).factorial : ℝ) * 16 ^ (2*j-1))

private theorem emCorrection_bound (w : ℂ) (hn : ‖w‖ ≤ 20)
    (j : ℕ) (hj : j ≤ 6) : ‖emCorrection w j‖ ≤ correctionMajorant j := by
  simp only [emCorrection, correctionMajorant, norm_div, norm_mul, norm_pow,
    Complex.norm_ratCast, Complex.norm_natCast, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (emRising_bound w hn (2*j-1) (by omega)) (abs_nonneg _)

private theorem corrections_bound (w : ℂ) (hn : ‖w‖ ≤ 20) :
    ‖∑ j ∈ Finset.Icc 1 6, emCorrection w j‖ ≤ 1 := by
  have hsum : (∑ j ∈ Finset.Icc 1 6, correctionMajorant j) ≤ 1 := by
    rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]
    norm_num [Finset.sum_insert, correctionMajorant, emEven, Nat.factorial]
  refine (norm_sum_le _ _).trans (le_trans ?_ hsum)
  exact Finset.sum_le_sum fun j hj => emCorrection_bound w hn j (Finset.mem_Icc.mp hj).2

private theorem emBracket_bound (w : ℂ) (hn : ‖w‖ ≤ 20) (hd : 12 ≤ ‖w - 1‖) :
    ‖1 / 2 + 16 / (w-1) + ∑ j ∈ Finset.Icc 1 6, emCorrection w j‖ ≤ 3 := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, norm_one, Complex.norm_two]
  have hdiv : ‖(16 : ℂ) / (w-1)‖ ≤ 16 / 12 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hhalf.le hdiv))
    (corrections_bound w hn)).trans ?_
  norm_num

theorem diskEM_bound (w : ℂ) (hr : -2 ≤ w.re) (hn : ‖w‖ ≤ 20)
    (hd : 12 ≤ ‖w - 1‖) : ‖diskEM w‖ ≤ 4608 := by
  have hsum : ‖∑ n ∈ Finset.Ico 1 16, emPower n w‖ ≤ 3840 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.Ico (1 : ℕ) 16, (256 : ℝ) := by
        refine Finset.sum_le_sum fun n hn' => ?_
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn'
        exact emPower_bound w hr n hl hu.le
      _ = 3840 := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; norm_num
  unfold diskEM
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hsum (mul_le_mul (emPower_bound w hr 16 (by norm_num) le_rfl)
    (emBracket_bound w hn hd) (norm_nonneg _) (by norm_num))).trans ?_
  norm_num

end BKQ.Certificate.Strip
end
