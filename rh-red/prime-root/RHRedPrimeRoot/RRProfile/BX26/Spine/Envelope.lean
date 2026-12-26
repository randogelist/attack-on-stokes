import RHRedPrimeRoot.RRProfile.BX26.Spine.Arithmetic

/-! The affine correction is controlled at the single value V(2) = 1. -/
set_option autoImplicit false
noncomputable section

namespace RHRedPrimeRoot.RRProfile.BX26

def logV (n : ℕ) : ℝ := Real.log (V n : ℝ)

theorem prefixLCM_eq (n : ℕ) : prefixLCM n = Nat.lcmUpto n := by
  have h (m : ℕ) : prefixLCM n ∣ m ↔ Nat.lcmUpto n ∣ m := by
    rw [lcm_divides_iff, Nat.lcmUpto, Finset.lcm_dvd_iff]
    simp only [Finset.mem_Icc, id_eq, and_imp]
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem logV_eq_psi (n : ℕ) :
    logV n = ∑ m ∈ Finset.range n, Chebyshev.psi m := by
  have h (k : ℕ) (_ : k ∈ Finset.range n) : (prefixLCM k : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (prefix_pos k))
  rw [logV, V_prod, Nat.cast_prod, Real.log_prod h]
  apply Finset.sum_congr rfl
  intro k _
  rw [prefixLCM_eq, Chebyshev.psi_eq_log_lcmUpto]

def Envelope : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, |logV n - ((n : ℝ)^2 / 2 - c * n)| ≤
    (n : ℝ) * Real.sqrt n / 20 + 4

theorem log_test_iff (b j : ℕ) (hb : 0 < b) :
    V (2 * j ^ 2) < b ^ (j ^ 3) * V (j ^ 2) ^ 4 ↔
      logV (2 * j ^ 2) - 4 * logV (j ^ 2) < (j : ℝ)^3 * Real.log b := by
  have hL : 0 < (V (2 * j ^ 2) : ℝ) := by exact_mod_cast V_pos _
  have hV : 0 < (V (j ^ 2) : ℝ) := by exact_mod_cast V_pos _
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have hR : 0 < (b : ℝ) ^ (j ^ 3) * (V (j ^ 2) : ℝ) ^ 4 := by positivity
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    ← Real.log_lt_log_iff hL hR, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  unfold logV
  push_cast
  constructor <;> intro h <;> linarith only [h]

private theorem sqrt_two_bound : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_iff]
  norm_num

private theorem affine_bound (c : ℝ)
    (h : ∀ n : ℕ, |logV n - ((n : ℝ)^2 / 2 - c * n)| ≤
      (n : ℝ) * Real.sqrt n / 20 + 4) : c ≤ 31 / 10 := by
  have he := (abs_le.mp (h 2)).2
  have hv : V 2 = 1 := by decide
  rw [logV, hv, Nat.cast_one, Real.log_one, Nat.cast_ofNat] at he
  linarith only [he, sqrt_two_bound]

private theorem cubic_budget (x : ℝ) (hx : 7 ≤ x) :
    (31 / 5) * x^2 + (7 / 20) * x^3 + 20 < x^3 * Real.log 4 := by
  have hx0 : 0 < x := by linarith
  have h2 : (49 : ℝ) ≤ x^2 := by nlinarith
  have h3 : 7 * x^2 ≤ x^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have hlog : (4 : ℝ) / 3 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9]
  apply lt_trans _ (mul_lt_mul_of_pos_left hlog (pow_pos hx0 3))
  linarith only [h2, h3]

theorem logV_envelope_bound (env : Envelope) (j : ℕ) (hj : 7 ≤ j) :
    logV (2 * j ^ 2) - 4 * logV (j ^ 2) < (j : ℝ)^3 * Real.log 4 := by
  obtain ⟨c, h⟩ := env
  have hc := affine_bound c h
  have hu := (abs_le.mp (h (2 * j ^ 2))).2
  have hl := (abs_le.mp (h (j ^ 2))).1
  have hj0 : (0 : ℝ) ≤ j := by positivity
  push_cast at hu hl
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hj0] at hu
  rw [Real.sqrt_sq hj0] at hl
  have hs := mul_le_mul_of_nonneg_right sqrt_two_bound
    (show (0 : ℝ) ≤ (j : ℝ)^3 by positivity)
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg (j : ℝ))
  have hj' : (7 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  apply lt_of_le_of_lt _ (cubic_budget j hj')
  linarith only [hu, hl, hs, hc']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finite_four (j : ℕ) (hj : 2 ≤ j) (hlt : j < 7) :
    V (2 * j ^ 2) < 4 ^ (j ^ 3) * V (j ^ 2) ^ 4 := by
  interval_cases j <;> decide

theorem four_of_envelope (env : Envelope) : IntegerTest 4 := by
  intro j hj
  rcases lt_or_ge j 7 with h | h
  · exact finite_four j hj h
  · apply (log_test_iff 4 j (by decide)).mpr
    simpa using logV_envelope_bound env j h

theorem bases_of_envelope (env : Envelope) (b : ℕ) :
    IntegerTest b ↔ 4 ≤ b :=
  ⟨base_minimal b, fun hb => test_mono hb (four_of_envelope env)⟩

end RHRedPrimeRoot.RRProfile.BX26
end
