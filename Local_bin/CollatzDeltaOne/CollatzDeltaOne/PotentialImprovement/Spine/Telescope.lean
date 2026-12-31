import CollatzDeltaOne.PotentialImprovement.Spine.IntervalCertificate

open MeasureTheory intervalIntegral

namespace CollatzDeltaOne.PotentialImprovement

theorem integralTelescope (s : ℝ → ℝ) (U : ℕ → ℝ) (n : ℕ)
    (hs : ∀ a b : ℝ, IntervalIntegrable s volume a b) :
    (∑ j ∈ Finset.range n, ∫ x in U (j+1)..U j, s x) =
      ∫ x in U n..U 0, s x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hs (U (n+1)) (U n)) (hs (U n) (U 0))

theorem integralGridLower (s : ℝ → ℝ) (U : ℕ → ℝ)
    (L : ℕ → ℝ) (n : ℕ)
    (hs : ∀ a b : ℝ, IntervalIntegrable s volume a b)
    (hL : ∀ j < n, L j ≤ ∫ x in U (j+1)..U j, s x) :
    (∑ j ∈ Finset.range n, L j) ≤ ∫ x in U n..U 0, s x := by
  rw [← integralTelescope s U n hs]
  apply Finset.sum_le_sum
  intro j hj
  exact hL j (Finset.mem_range.mp hj)

end CollatzDeltaOne.PotentialImprovement
