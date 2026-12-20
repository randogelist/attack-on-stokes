import AttackOnTPC.RHTPC.Spine.Divisors
import AttackOnTPC.RHTPC.Spine.LogWeight

/-! Finite cost of replacing the two logarithmic weights by harmonic differences. -/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

private theorem weight_log_bound {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    |Real.log m| ≤ H (N ^ 2) := by
  have hterm : (m : ℝ)⁻¹ ≤ H m := by
    unfold H
    exact Finset.single_le_sum (f := fun i : ℕ => (i : ℝ)⁻¹)
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
  have hdelta := (le_abs_self (Real.log m - h m)).trans (h_log_error hm)
  rw [h] at hdelta
  rw [abs_of_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm))]
  refine le_trans ?_ (divisor_H_mono (Nat.pow_le_pow_left hmN 2))
  linarith only [hterm, hdelta]

private theorem weight_delta_bound {m Z : ℕ} (hm : 1 ≤ m) (hz : 1 ≤ Z)
    (hzm : Z ≤ 2 * m) : |Real.log m - h m| ≤ 2 / (Z : ℝ) := by
  have hm0 : 0 < m := hm
  have hz0 : 0 < Z := hz
  refine (h_log_error hm).trans ?_
  rw [le_div_iff₀ (show (0 : ℝ) < Z by exact_mod_cast hz0), mul_comm,
    ← div_eq_mul_inv, div_le_iff₀ (show (0 : ℝ) < m by exact_mod_cast hm0)]
  exact_mod_cast hzm

private theorem weight_term_bound {X Z p d : ℕ} (hz : 1 ≤ Z) (hcut : Z ^ 3 ≤ X + 2)
    (hp : p ∈ starts X) (hd : d ∈ largeDivisors X p) :
    |Real.log p * (mob d * Real.log d) - h p * (mob d * h d)| ≤
      (4 / (Z : ℝ)) * H ((X + 2) ^ 2) := by
  unfold starts at hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  unfold largeDivisors at hd
  obtain ⟨hdmem, hdlarge⟩ := Finset.mem_filter.mp hd
  have hdp := Nat.divisor_le hdmem
  have hzd : Z ≤ d := by
    by_contra! hlt
    exact (not_le_of_gt hdlarge) ((Nat.pow_le_pow_left hlt.le 3).trans hcut)
  have hpd := weight_delta_bound (m := p) (by omega) hz (by omega)
  have hdd := weight_delta_bound (m := d) (by omega) hz (by omega)
  let M := H ((X + 2) ^ 2)
  have hM : 0 ≤ M := divisor_H_nonneg _
  have hlog : |Real.log d| ≤ M := weight_log_bound (N := X + 2) (hz.trans hzd) (by omega)
  have hhp : |h p| ≤ M := divisor_abs_h (n := p) (N := X + 2) (by omega)
  have hmd : |mob d * Real.log d| ≤ M := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (divisor_abs_mob d) hlog
      (abs_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
  have hpm : |h p * mob d| ≤ M := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hhp (divisor_abs_mob d) (abs_nonneg _) hM
  calc
    _ = |(Real.log p - h p) * (mob d * Real.log d) +
          (h p * mob d) * (Real.log d - h d)| := by
      congr 1
      ring
    _ ≤ |(Real.log p - h p) * (mob d * Real.log d)| +
          |(h p * mob d) * (Real.log d - h d)| := abs_add_le _ _
    _ ≤ 2 / (Z : ℝ) * M + M * (2 / (Z : ℝ)) := by
      rw [abs_mul (Real.log p - h p), abs_mul (h p * mob d)]
      exact add_le_add (mul_le_mul hpd hmd (abs_nonneg _) (by positivity))
        (mul_le_mul hpm hdd (abs_nonneg _) hM)
    _ = _ := by dsimp only [M]; ring

/-- The divisor cutoff controls the cost of both weight replacements. -/
theorem weight_error_bound (X : ℕ) (Z : ℕ) (hz : 1 ≤ Z) (hcut : Z ^ 3 ≤ X + 2) :
    |largeLog X - R X| ≤ (4 / (Z : ℝ)) * ((X : ℝ) + 2) * H ((X + 2) ^ 2) ^ 2 := by
  let M := H ((X + 2) ^ 2)
  let W := (4 / (Z : ℝ)) * M
  have hW : 0 ≤ W := mul_nonneg (by positivity) (divisor_H_nonneg _)
  unfold largeLog R
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ starts X, ((largeDivisors X p).card : ℝ) * W := by
      refine Finset.sum_le_sum ?_
      intro p hp
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ largeDivisors X p, W :=
          Finset.sum_le_sum fun d hd => weight_term_bound hz hcut hp hd
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ p ∈ starts X, ((largeDivisors X p).card : ℝ)) * W :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (((X : ℝ) + 2) * M) * W := by
      refine mul_le_mul_of_nonneg_right ?_ hW
      exact (divisor_count_bound X).trans
        (mul_le_mul_of_nonneg_left (divisor_H_mono (divisor_le_sq _)) (by positivity))
    _ = _ := by dsimp only [W, M]; ring

end AttackOnTPC.RHTPC
