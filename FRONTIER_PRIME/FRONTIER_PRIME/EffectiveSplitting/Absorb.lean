import FRONTIER_PRIME.TripleWeights.Scale

/-! Absorb the fifth power of the logarithmic loss at the shared sieve scale. -/

set_option autoImplicit false

namespace FrontierPrime.ES

theorem window_absorb_error {x k n B U : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (hb : 0 ≤ B) (hu : 0 ≤ U) (hpow : k ^ 50 ≤ x)
    (h : U ≤ B * Real.sqrt x * k ^ 5 * n) :
    U ^ 5 ≤ B ^ 5 * x ^ 3 * n ^ 5 := by
  have hk25 : k ^ 25 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (pow_nonneg hk 25) hx).mpr
    rw [← pow_mul]
    exact hpow
  calc
    U ^ 5 ≤ (B * Real.sqrt x * k ^ 5 * n) ^ 5 := pow_le_pow_left₀ hu h 5
    _ = (B ^ 5 * Real.sqrt x ^ 5 * n ^ 5) * k ^ 25 := by ring
    _ ≤ (B ^ 5 * Real.sqrt x ^ 5 * n ^ 5) * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hk25 (by positivity)
    _ = B ^ 5 * (Real.sqrt x ^ 2) ^ 3 * n ^ 5 := by ring
    _ = B ^ 5 * x ^ 3 * n ^ 5 := by rw [Real.sq_sqrt hx]

theorem small_scale {K X : ℕ} (hK : 1 ≤ K) (hsize : (K ^ 3) ^ 20 ≤ X)
    (hl : Real.log (X : ℝ) ≤ 60 * Real.log ((K : ℝ) + 1)) :
    1 ≤ X ∧ (K : ℝ) ^ 50 ≤ (X : ℝ) ∧ Real.log (X : ℝ) ≤ 60 * (K : ℝ) := by
  rw [← pow_mul] at hsize
  have h50 : K ^ 50 ≤ X :=
    (pow_le_pow_right₀ hK (by decide : (50 : ℕ) ≤ 3 * 20)).trans hsize
  have hk50 : 1 ≤ K ^ 50 := one_le_pow₀ hK
  have hx : 1 ≤ X := hk50.trans h50
  have hlog : Real.log ((K : ℝ) + 1) ≤ (K : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (K : ℝ) + 1 by positivity)
    linarith
  exact ⟨hx, by exact_mod_cast h50, hl.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))⟩

end FrontierPrime.ES
