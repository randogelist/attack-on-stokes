import CollatzDeltaOne.Monks.Spine.Orbit

set_option autoImplicit false
set_option maxHeartbeats 1200000

open CollatzAP

namespace CollatzDeltaOne.Monks

private theorem fork_four (y : ℕ) :
    orbit 4 y = H (H (H (H y))) := by
  rfl

private theorem fork_unit (k c : ℕ) (hc : c % 3 ≠ 0) :
    (48 * k + c) % 3 ≠ 0 := by
  rw [Nat.add_mod, Nat.mul_mod, show 48 % 3 = 0 by decide,
      Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  exact hc

/-- Each positive target coprime to three admits a four-step predecessor
    coprime to three, strictly below its all-even predecessor. -/
theorem fork_preimage (n : ℕ) (hn : 0 < n) (hu : n % 3 ≠ 0) :
    ∃ y : ℕ, 0 < y ∧ y < 16 * n ∧ y % 3 ≠ 0 ∧ orbit 4 y = n := by
  let k := n / 9
  have hdec : n = 9 * k + n % 9 := by
    rw [Nat.add_comm]
    exact (Nat.mod_add_div n 9).symm
  have hr : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨
      n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
    have ht : (n % 9) % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)]
      exact hu
    have hl := Nat.mod_lt n (by decide : 0 < 9)
    generalize n % 9 = r at ht hl ⊢
    revert ht
    interval_cases r <;> decide
  rcases hr with h | h | h | h | h | h
  · rw [h] at hdec
    refine ⟨48 * k + 4, by omega, by omega, fork_unit k 4 (by decide), ?_⟩
    rw [fork_four, show 48 * k + 4 = 2 * (2 * (2 * (6 * k) + 1)) by omega,
        h_double, h_double, h_double_add_one,
        show 3 * (6 * k) + 2 = 2 * n by omega, h_double]
  · rw [h] at hdec
    refine ⟨48 * k + 8, by omega, by omega, fork_unit k 8 (by decide), ?_⟩
    rw [fork_four, show 48 * k + 8 = 2 * (2 * (2 * (2 * (3 * k) + 1))) by omega,
        h_double, h_double, h_double, h_double_add_one]
    omega
  · rw [h] at hdec
    refine ⟨48 * k + 20, by omega, by omega, fork_unit k 20 (by decide), ?_⟩
    rw [fork_four, show 48 * k + 20 = 2 * (2 * (2 * (6 * k + 2) + 1)) by omega,
        h_double, h_double, h_double_add_one,
        show 3 * (6 * k + 2) + 2 = 2 * n by omega, h_double]
  · rw [h] at hdec
    refine ⟨48 * k + 26, by omega, by omega, fork_unit k 26 (by decide), ?_⟩
    rw [fork_four, show 48 * k + 26 = 2 * (2 * (12 * k + 6) + 1) by omega,
        h_double, h_double_add_one,
        show 3 * (12 * k + 6) + 2 = 2 * (2 * n) by omega, h_double, h_double]
  · rw [h] at hdec
    refine ⟨48 * k + 37, by omega, by omega, fork_unit k 37 (by decide), ?_⟩
    rw [fork_four, show 48 * k + 37 = 2 * (24 * k + 18) + 1 by omega,
        h_double_add_one,
        show 3 * (24 * k + 18) + 2 = 2 * (2 * (2 * n)) by omega,
        h_double, h_double, h_double]
  · rw [h] at hdec
    refine ⟨48 * k + 40, by omega, by omega, fork_unit k 40 (by decide), ?_⟩
    rw [fork_four, show 48 * k + 40 = 2 * (2 * (2 * (2 * (3 * k + 2) + 1))) by omega,
        h_double, h_double, h_double, h_double_add_one]
    omega

end CollatzDeltaOne.Monks
