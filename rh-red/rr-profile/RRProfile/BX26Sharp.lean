import RRProfile.BX26Unconditional

/-!
Extra candidate for rh-red/rr-profile/RRProfile/BX26Sharp.lean.
The estimates through three_iff_of_envelope need only the contour envelope.
The last two declarations use the separate project arithmetic application.
-/

set_option autoImplicit false

namespace RRProfile.BX26.Sharp

open RHRedPrimeRoot.RRProfile.BX26

private theorem log_two_lower : (56 : ℝ) / 81 < Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private theorem at_six (c : ℝ)
    (h : ∀ n : ℕ, |logV n - ((n : ℝ)^2 / 2 - c * n)| ≤
      (n : ℝ) * Real.sqrt n / 20 + 4) : c ≤ 7 / 3 := by
  have he := (abs_le.mp (h 6)).2
  have hs : Real.sqrt 6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hv : (2 : ℝ) ^ 13 < (V 6 : ℝ) := by
    exact_mod_cast (show (2 : ℕ) ^ 13 < V 6 by decide)
  have hl := Real.log_lt_log (by positivity) hv
  rw [Real.log_pow] at hl
  unfold logV at he
  push_cast at he hl
  linarith only [he, hs, hl, log_two_lower]

private theorem tail_budget (x : ℝ) (hx : 14 ≤ x) :
    (14 / 3) * x^2 + (7 / 20) * x^3 + 20 < x^3 * Real.log 2 := by
  have h2 : (196 : ℝ) ≤ x^2 := by nlinarith
  have h3 : 14 * x^2 ≤ x^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have hx0 : 0 < x := by linarith
  apply lt_trans _ (mul_lt_mul_of_pos_left log_two_lower (pow_pos hx0 3))
  linarith only [h2, h3]

theorem two_tail (env : Envelope) (j : ℕ) (hj : 14 ≤ j) :
    V (2 * j ^ 2) < 2 ^ (j ^ 3) * V (j ^ 2) ^ 4 := by
  apply (log_test_iff 2 j (by decide)).mpr
  obtain ⟨c, h⟩ := env
  have hu := (abs_le.mp (h (2 * j ^ 2))).2
  have hl := (abs_le.mp (h (j ^ 2))).1
  have hj0 : (0 : ℝ) ≤ j := by positivity
  push_cast at hu hl ⊢
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hj0] at hu
  rw [Real.sqrt_sq hj0] at hl
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hs' := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ (j : ℝ)^3 by positivity)
  have hc := mul_le_mul_of_nonneg_right (at_six c h) (sq_nonneg (j : ℝ))
  have hj' : (14 : ℝ) ≤ j := by exact_mod_cast hj
  apply lt_of_le_of_lt _ (tail_budget j hj')
  linarith only [hu, hl, hs', hc]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem two_small (j : ℕ) (hj : 2 ≤ j) (hlt : j < 14) :
    V (2 * j ^ 2) < 2 ^ (j ^ 3) * V (j ^ 2) ^ 4 ↔ 6 ≤ j := by
  interval_cases j <;> decide

theorem two_iff_of_envelope (env : Envelope) (j : ℕ) (hj : 2 ≤ j) :
    V (2 * j ^ 2) < 2 ^ (j ^ 3) * V (j ^ 2) ^ 4 ↔ 6 ≤ j := by
  rcases lt_or_ge j 14 with h | h
  · exact two_small j hj h
  · exact ⟨fun _ => by omega, fun _ => two_tail env j h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem three_iff_of_envelope (env : Envelope) (j : ℕ) (hj : 2 ≤ j) :
    V (2 * j ^ 2) < 3 ^ (j ^ 3) * V (j ^ 2) ^ 4 ↔ 3 ≤ j := by
  rcases lt_or_ge j 6 with h | h
  · interval_cases j <;> decide
  · refine ⟨fun _ => by omega, fun _ => ?_⟩
    exact lt_of_lt_of_le ((two_iff_of_envelope env j hj).mpr h)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))

theorem two_iff (j : ℕ) (hj : 2 ≤ j) :
    V (2 * j ^ 2) < 2 ^ (j ^ 3) * V (j ^ 2) ^ 4 ↔ 6 ≤ j :=
  two_iff_of_envelope RRProfile.BX26.Unconditional.envelope j hj

theorem three_iff (j : ℕ) (hj : 2 ≤ j) :
    V (2 * j ^ 2) < 3 ^ (j ^ 3) * V (j ^ 2) ^ 4 ↔ 3 ≤ j :=
  three_iff_of_envelope RRProfile.BX26.Unconditional.envelope j hj

#print axioms two_iff_of_envelope
#print axioms three_iff_of_envelope
#print axioms two_iff
#print axioms three_iff

end RRProfile.BX26.Sharp
