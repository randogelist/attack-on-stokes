import CollatzDeltaOne.PotentialImprovement.Spine.FixedPower

namespace CollatzDeltaOne.PotentialImprovement

theorem powerUp33_sound (P a : ℕ) (hP : 0 < P) :
    ((a : ℝ)/P)^33 ≤ (powerUp33 P a : ℝ)/P := by
  let x : ℝ := (a : ℝ)/P
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h2 := mulUp_bound P a a x x hP hx hx le_rfl le_rfl
  have h4 := mulUp_bound P (mulUp P a a) (mulUp P a a)
    (x*x) (x*x) hP (mul_nonneg hx hx) (mul_nonneg hx hx) h2 h2
  have h8 := mulUp_bound P _ _ _ _ hP
    (mul_nonneg (mul_nonneg hx hx) (mul_nonneg hx hx))
    (mul_nonneg (mul_nonneg hx hx) (mul_nonneg hx hx)) h4 h4
  have h16 := mulUp_bound P _ _ _ _ hP
    (by positivity) (by positivity) h8 h8
  have h32 := mulUp_bound P _ _ _ _ hP
    (by positivity) (by positivity) h16 h16
  have h33 := mulUp_bound P _ a _ x hP
    (by positivity) hx h32 le_rfl
  unfold powerUp33 powerUp32
  dsimp [x] at h33
  convert h33 using 1 <;> ring

end CollatzDeltaOne.PotentialImprovement
