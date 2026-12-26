import RHRedPrimeRoot.RRProfile.BX24.Spine.Rounding

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX24

/-- The analytic inputs are the line bound and one family of growing
blocks off the line. This implication isolates (43) from the zero theory. -/
theorem integer_test {P : Prop} {H M : ℕ → ℝ} {h k : ℕ → ℤ}
    (hh : ∀ n : ℕ, 1 ≤ n → Certified n (H n) (h n))
    (hk : ∀ n : ℕ, 1 ≤ n → Certified n (M n) (k n))
    (hm : ∀ n : ℕ, 1 ≤ n → 0 ≤ M n)
    (onLine : P → ∀ n : ℕ, 1 ≤ n → |H n| ≤ M n)
    (offLine : ¬ P → ∃ c R : ℝ, 0 < c ∧ 1 < R ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * R ^ N ≤ |H n| / (1 + M n)) :
    (P ↔ ∀ n : ℕ, 1 ≤ n → excess (h n) (k n) = 0) ∧
    (P ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → excess (h n) (k n) = 0) := by
  have forward : P → ∀ n : ℕ, 1 ≤ n → excess (h n) (k n) = 0 := by
    intro hp n hn
    apply (excess_zero_iff _ _).mpr
    apply guard_of_bound _ _ _ _ (hh n hn).scaled_error (hk n hn).scaled_error
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    exact mul_le_mul_of_nonneg_left (onLine hp n hn) (by positivity)
  have reverse : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → excess (h n) (k n) = 0) → P := by
    rintro ⟨N, hN⟩
    by_contra hp
    obtain ⟨c, R, hc, hr, hb⟩ := offLine hp
    obtain ⟨n, hn, hgt⟩ := unbounded_blocks (B := fun i => |H i| / (1 + M i)) hc hr hb (max N 1)
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hs := (score_sandwich (hh n hn1) (hk n hn1) (hm n hn1)).2
    have hz := hN n ((le_max_left _ _).trans hn)
    simp only [score, hz, Int.cast_zero, zero_div, mul_zero, zero_add] at hs
    exact (not_le_of_gt hgt) hs
  exact ⟨⟨forward, fun h₀ => reverse ⟨1, h₀⟩⟩, ⟨fun hp => ⟨1, forward hp⟩, reverse⟩⟩

#print axioms scaled_tail_budget
#print axioms Certified.scaled_error
#print axioms score_sandwich
#print axioms integer_test

end RHRedPrimeRoot.RRProfile.BX24
