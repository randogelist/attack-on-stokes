import OddZeta.Uniform10r3.Spine.Gap

/-! The four variance integrals after evaluation and the exact rate comparison.
The parameter g stands for Euler's constant. Its numerical value is immaterial. -/


noncomputable section

namespace UniformOddZeta

def varianceCost (x g : ℝ) : ℝ :=
  let f₂ := 4 * (g + Real.log (20 / 7)) - 647 / 100
  let f₁₄ := 49 * (g + Real.log 2) / 25 - 49 / 20
  let f₁₇ := 289 * (g + Real.log (17 / 7)) / 100 - 419 / 100
  let f₃ := 9 * (g - Real.log (7 / 3)) / 100 + 3 / 40
  (f₂ + x ^ 2 * f₁₄ - 2 * x * (f₁₇ - f₃)) / 8

def classSaving (x : ℝ) : ℝ :=
  d * (1 - d) / 16 + (11 - 4 * x) * (1 - d) ^ 2 / 64

def arithmeticRate (x g : ℝ) : ℝ :=
  2 * C x ^ 2 * (g - Real.log d) - C x * d - varianceCost x g
    - ((2 * x - 2) ^ 2 * (1 - d) ^ 2 + (2 * x - 1) ^ 2 * (2 * d - 1)) / 16
    + classSaving x

def analyticRate (x : ℝ) : ℝ := T x - C x ^ 2 * Real.log 4

set_option maxHeartbeats 900000 in
theorem cancel_euler (x g : ℝ) :
    arithmeticRate x g + C x ^ 2 * Real.log 4 = Pstar x := by
  have ha : Real.log (20 / 7) = Real.log 2 - Real.log d := by
    have eq : (20 : ℝ) / 7 = 2 / d := by norm_num [d]
    rw [eq, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num [d] : d ≠ 0)]
  have hb : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  dsimp only [arithmeticRate, varianceCost, classSaving, Pstar]
  rw [ha, hb]
  dsimp only [C, d]
  ring

theorem rate_difference (x g : ℝ) :
    arithmeticRate x g - analyticRate x = Pstar x - T x := by
  rw [← cancel_euler x g]
  unfold analyticRate
  ring

theorem rate_margin (x g : ℝ) (hx : 10 / 3 ≤ x)
    (h1 : (10498 : ℝ) / 10000 < Real.log (20 / 7))
    (h2 : Real.log 2 < 6932 / 10000)
    (h3 : (8873 : ℝ) / 10000 < Real.log (17 / 7))
    (h4 : (8472 : ℝ) / 10000 < Real.log (7 / 3)) :
    3419 / 1000000 < arithmeticRate x g - analyticRate x := by
  rw [rate_difference]
  exact gap x hx h1 h2 h3 h4

end UniformOddZeta
