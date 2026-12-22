import PrimeHarness.Spine.Search

/-!
For any Boolean test, accepting powers at every level and successful
search at every level are equivalent for the very same base.
-/
set_option autoImplicit false

namespace PrimeHarness

/-- Only the exponent may vary with the level. -/
theorem powers_iff_halts_at (C : Test) (p : ℕ) :
    (∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ C d (p ^ k) = true) ↔
      (∀ d : ℕ, HaltsTrue C p d) :=
  forall_congr' fun d => (halts_iff C p d).symm

/-- Preserve the prime witness in both directions. -/
theorem one_prime_powers_iff_halts (C : Test) :
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, ∃ k : ℕ, 0 < k ∧ C d (p ^ k) = true) ↔
    (∃ p : ℕ, Nat.Prime p ∧ ∀ d : ℕ, HaltsTrue C p d) := by
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (powers_iff_halts_at C p).mp h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (powers_iff_halts_at C p).mpr h⟩

end PrimeHarness
