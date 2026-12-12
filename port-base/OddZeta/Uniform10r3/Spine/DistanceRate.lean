import OddZeta.Uniform10r3.Spine.Cancellation

/-! A direct distance calculation for the four constants. For T ≤ 2
the truncation at d=7/10 excludes at most two multiples of a larger
prime power. This file checks the resulting constants algebraically. -/
noncomputable section
namespace UniformOddZeta.Distance

def shape (T : ℝ) : ℝ :=
  T*d + T^2 * (Real.log T - 3/2) - (max (T-d) 0)^2 - (max (T-2*d) 0)^2/2

def distanceCost (x : ℝ) : ℝ :=
  (shape 2 + x^2 * shape (2*d) - 2*x * (shape (1+d) - shape (1-d))) / 8

theorem shape_values :
    shape 2 = 4 * Real.log 2 - 647 / 100 ∧
    shape (2*d) = 49 * Real.log (2*d) / 25 - 49 / 20 ∧
    shape (1+d) = 289 * Real.log (1+d) / 100 - 419 / 100 ∧
    shape (1-d) = 9 * Real.log (1-d) / 100 + 3 / 40 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold shape d <;> norm_num [max_def] <;> ring

theorem distance_cost_eq (x : ℝ) :
    distanceCost x = varianceCost x (Real.log d) := by
  obtain ⟨h1,h2,h3,h4⟩ := shape_values
  have ha : Real.log d + Real.log (20/7) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num [d]) (by norm_num), show d * (20/7) = 2 by norm_num [d]]
  have hb : Real.log d + Real.log 2 = Real.log (2*d) := by
    rw [← Real.log_mul (by norm_num [d]) (by norm_num), mul_comm]
  have hc : Real.log d + Real.log (17/7) = Real.log (1+d) := by
    rw [← Real.log_mul (by norm_num [d]) (by norm_num), show d * (17/7) = 1+d by norm_num [d]]
  have he : Real.log d - Real.log (7/3) = Real.log (1-d) := by
    rw [← Real.log_div (by norm_num [d]) (by norm_num), show d / (7/3) = 1-d by norm_num [d]]
  unfold distanceCost
  dsimp only [varianceCost]
  rw [h1,h2,h3,h4,ha,hb,hc,he]

theorem distance_log_coeff (x : ℝ) :
    (2^2 + x^2 * (2*d)^2 - 2*x * ((1+d)^2 - (1-d)^2)) / 8 = 2 * C x ^ 2 := by
  unfold C
  ring

theorem direct_rate (x g : ℝ) :
    arithmeticRate x g =
      -C x*d - distanceCost x -
        ((2*x-2)^2*(1-d)^2 + (2*x-1)^2*(2*d-1))/16 + classSaving x := by
  have h1 := cancel_euler x g
  have h2 := cancel_euler x (Real.log d)
  have he := add_right_cancel (h1.trans h2.symm)
  rw [he, distance_cost_eq]
  unfold arithmeticRate
  ring

#print axioms UniformOddZeta.Distance.direct_rate
end UniformOddZeta.Distance
