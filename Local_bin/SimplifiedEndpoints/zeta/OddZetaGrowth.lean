import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OddZetaGrowth

theorem firstCell_le_sum (cell : ℕ → ℝ) (h : ∀ j, 0 ≤ cell j) (m : ℕ) :
    cell 0 ≤ (Finset.range (m + 1)).sum cell :=
  Finset.single_le_sum (fun j _ => h j) (Finset.mem_range.mpr (Nat.zero_lt_succ m))

/-- In either logarithmic or exponential coordinates, eventual growth at every
subcritical rate rules out cofinal upper bounds at arbitrarily small rates. -/
theorem incompatibleRates {rate : ℝ} (hr : 0 < rate) {scale : ℝ → ℝ}
    (hscale : StrictMono scale) {V : ℕ → ℝ}
    (lower : ∀ a : ℝ, 0 < a → a < rate → ∃ N : ℕ, ∀ m ≥ N, scale (a * m) ≤ V m)
    (upper : ∀ a : ℝ, 0 < a → ∀ N : ℕ, ∃ m ≥ N, V m ≤ scale (a * m)) : False := by
  have ha := half_pos hr
  obtain ⟨N, hl⟩ := lower _ ha (half_lt_self hr)
  obtain ⟨m, hm, hu⟩ := upper _ (half_pos ha) (max N 1)
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hm)
  exact (not_lt_of_ge ((hl m ((le_max_left N 1).trans hm)).trans hu))
    (hscale (mul_lt_mul_of_pos_right (half_lt_self ha) hmpos))

end OddZetaGrowth
