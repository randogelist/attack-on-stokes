import Mathlib

namespace OZDI

-- A nonzero signed increment excludes recurrent zero increments.
theorem increment_excludes_recurrent_zero (u : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ n ≥ N, 0 < u (n+1) - u n)
    (hzero : ∀ n : ℕ, ∃ m ≥ n, u (m+1) = u m) : False := by
  obtain ⟨m, hm, he⟩ := hzero N
  have hp := hpos m hm
  rw [he, sub_self] at hp
  exact (lt_irrefl 0) hp

theorem signed_increment_ne (u : ℕ → ℝ) (n : ℕ)
    (h : u (n+1) - u n ≠ 0) : u (n+1) ≠ u n := by
  intro he
  exact h (sub_eq_zero.mpr he)

end OZDI
