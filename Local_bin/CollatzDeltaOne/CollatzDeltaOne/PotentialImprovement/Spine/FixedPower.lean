import CollatzDeltaOne.PotentialImprovement.Spine.FixedPoint

namespace CollatzDeltaOne.PotentialImprovement

def powerDown32 (P a : ℕ) : ℕ :=
  let a2 := mulDown P a a
  let a4 := mulDown P a2 a2
  let a8 := mulDown P a4 a4
  let a16 := mulDown P a8 a8
  mulDown P a16 a16

def powerUp32 (P a : ℕ) : ℕ :=
  let a2 := mulUp P a a
  let a4 := mulUp P a2 a2
  let a8 := mulUp P a4 a4
  let a16 := mulUp P a8 a8
  mulUp P a16 a16

def powerDown33 (P a : ℕ) : ℕ :=
  mulDown P (powerDown32 P a) a

def powerUp33 (P a : ℕ) : ℕ :=
  mulUp P (powerUp32 P a) a

theorem mulDown_bound (P a b : ℕ) (x y : ℝ)
    (hP : 0 < P) (ha : (a : ℝ)/P ≤ x)
    (hb : (b : ℝ)/P ≤ y) :
    (mulDown P a b : ℝ)/P ≤ x*y := by
  exact (mulDown_sound P a b hP).trans
    (mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha))

theorem mulUp_bound (P a b : ℕ) (x y : ℝ)
    (hP : 0 < P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ (a : ℝ)/P) (hb : y ≤ (b : ℝ)/P) :
    x*y ≤ (mulUp P a b : ℝ)/P := by
  exact (mul_le_mul ha hb hy (by positivity)).trans (mulUp_sound P a b hP)

theorem powerDown33_sound (P a : ℕ) (hP : 0 < P) :
    (powerDown33 P a : ℝ)/P ≤ ((a : ℝ)/P)^33 := by
  let x : ℝ := (a : ℝ)/P
  have h2 := mulDown_bound P a a x x hP le_rfl le_rfl
  have h4 := mulDown_bound P (mulDown P a a) (mulDown P a a)
    (x*x) (x*x) hP h2 h2
  have h8 := mulDown_bound P _ _ _ _ hP h4 h4
  have h16 := mulDown_bound P _ _ _ _ hP h8 h8
  have h32 := mulDown_bound P _ _ _ _ hP h16 h16
  have h33 := mulDown_bound P _ a _ x hP h32 le_rfl
  unfold powerDown33 powerDown32
  dsimp [x] at h33
  convert h33 using 1 <;> ring

end CollatzDeltaOne.PotentialImprovement
