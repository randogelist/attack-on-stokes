import Mathlib

namespace FrontierPrime

/-- Potential for summing the estimates over consecutive dyadic intervals. -/
noncomputable def profile (b : ℕ) (X : ℝ) : ℝ :=
  Real.log (Real.log X) ^ b / Real.log X

/-- Size of one dyadic contribution. -/
noncomputable def rate (b : ℕ) (X : ℝ) : ℝ :=
  Real.log (Real.log X) ^ b / (Real.log X) ^ 2

private theorem telescope_large_inputs :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      0 < (n : ℝ) ∧ Real.log 2 ≤ Real.log (n : ℝ) ∧
      6 ≤ Real.log (Real.log (n : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 : ℝ) (Real.exp (Real.exp 6)))
  have htwo : (2 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hN
  have hone : (1 : ℝ) ≤ (N : ℝ) := by linarith
  refine ⟨N, ?_, ?_⟩
  · exact_mod_cast hone
  intro n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := htwo.le.trans hn'
  have he : Real.exp (Real.exp 6) ≤ (n : ℝ) :=
    (le_max_right _ _).trans (hN.le.trans hn')
  have hx : Real.exp 6 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
  refine ⟨by linarith, Real.log_le_log (by norm_num) hn2, ?_⟩
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx

private theorem telescope_log_step {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log (x + c) ≤ Real.log x + c / x := by
  have hs : 0 < x + c := add_pos hx hc
  have h := Real.log_le_sub_one_of_pos (div_pos hs hx)
  have he : (x + c) / x - 1 = c / x := by
    field_simp <;> ring
  rw [Real.log_div hs.ne' hx.ne', he] at h
  linarith

private theorem telescope_power_step {y z t : ℝ}
    (hy : 6 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hz' : z ≤ y + t) (b : ℕ) (hb : b = 1 ∨ b = 2) :
    z ^ b ≤ y ^ b + t * y ^ b / 2 := by
  rcases hb with rfl | rfl
  · simp only [pow_one]
    have hy2 : 2 ≤ y := by linarith
    linarith [mul_le_mul_of_nonneg_left hy2 ht]
  · have hs : z ^ 2 ≤ (y + t) ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hz hz'
    have hu : 2 * y + t ≤ y ^ 2 / 2 := by
      nlinarith [sq_nonneg (y - 6)]
    nlinarith [mul_le_mul_of_nonneg_left hu ht]

private theorem telescope_compare {x c A B : ℝ}
    (hx : 0 < x) (hc : 0 < c) (hcx : c ≤ x) (hA : 0 ≤ A)
    (hB : B ≤ A + c / x * A / 2) :
    A / x ^ 2 ≤ 4 / c * (A / x - B / (x + c)) := by
  have hs : 0 < x + c := add_pos hx hc
  have hK : 0 ≤ 4 / c := by positivity
  have hd : 0 < 2 * x * (x + c) := by positivity
  have hden : 2 * x * (x + c) ≤ 4 * x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcx hx.le]
  calc
    A / x ^ 2 = 4 / c * (c * A / (4 * x ^ 2)) := by
      field_simp <;> ring
    _ ≤ 4 / c * (c * A / (2 * x * (x + c))) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (mul_nonneg hc.le hA) hd hden) hK
    _ = 4 / c * (A / x - (A + c / x * A / 2) / (x + c)) := by
      field_simp <;> ring
    _ ≤ 4 / c * (A / x - B / (x + c)) := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (div_le_div_of_nonneg_right hB hs.le) _) hK

/-- The same constant works for both powers once the double logarithm is at least six. -/
theorem rate_le_drop (b : ℕ) (hb : b = 1 ∨ b = 2) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      rate b (n : ℝ) ≤ K * (profile b (n : ℝ) - profile b ((2*n : ℕ) : ℝ)) := by
  obtain ⟨N, hN, hlarge⟩ := telescope_large_inputs
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 / Real.log 2, by positivity, N, hN, ?_⟩
  intro n hn
  obtain ⟨hnpos, hcx, hy⟩ := hlarge n hn
  have hx : 0 < Real.log (n : ℝ) := hc.trans_le hcx
  have hy0 : 0 ≤ Real.log (Real.log (n : ℝ)) := by linarith
  have hz : 0 ≤ Real.log (Real.log (n : ℝ) + Real.log 2) :=
    hy0.trans (Real.log_le_log hx (le_add_of_nonneg_right hc.le))
  have ht1 : Real.log 2 / Real.log (n : ℝ) ≤ 1 := (div_le_one hx).2 hcx
  have hB := telescope_power_step hy hz (div_pos hc hx).le ht1
    (telescope_log_step hx hc) b hb
  have hlog : Real.log ((2*n : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log 2 := by
    push_cast
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnpos.ne', add_comm]
  unfold rate profile
  rw [hlog]
  exact telescope_compare hx hc hcx (pow_nonneg hy0 b) hB

theorem profile_nonneg (b : ℕ) (hb : b = 1 ∨ b = 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → 0 ≤ profile b (n : ℝ) := by
  clear hb
  obtain ⟨N, hN, hlarge⟩ := telescope_large_inputs
  refine ⟨N, hN, ?_⟩
  intro n hn
  obtain ⟨_, hcx, hy⟩ := hlarge n hn
  have hy0 : 0 ≤ Real.log (Real.log (n : ℝ)) := by linarith
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonneg (pow_nonneg hy0 b) (hc.le.trans hcx)

end FrontierPrime
