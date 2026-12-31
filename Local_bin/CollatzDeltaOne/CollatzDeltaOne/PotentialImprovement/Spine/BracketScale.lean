import CollatzDeltaOne.PotentialImprovement.Spine.ActiveSelection

namespace CollatzDeltaOne.PotentialImprovement

theorem natPositivePart (a b : ℕ) :
    ((a-b : ℕ) : ℝ) = max 0 ((a : ℝ)-b) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · have h' : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast h')

theorem scaledPositivePart (a b Q : ℕ) (hQ : 0 < Q) :
    ((a-b : ℕ) : ℝ)/Q =
      max 0 ((a : ℝ)/Q-(b : ℝ)/Q) := by
  rw [natPositivePart]
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  by_cases h : (b : ℝ) ≤ a
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right
      (sub_nonneg.mpr (div_le_div_of_nonneg_right h hq.le)), sub_div]
  · have hh : (a : ℝ) ≤ b := le_of_not_ge h
    rw [max_eq_left (sub_nonpos.mpr hh), zero_div,
      max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right hh hq.le))]

end CollatzDeltaOne.PotentialImprovement
