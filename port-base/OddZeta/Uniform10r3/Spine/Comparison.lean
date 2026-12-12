import OddZeta.Uniform10r3.Spine.Window
import OddZeta.Uniform10r3.Spine.Logs
import OddZeta.Uniform10r3.Spine.Cancellation

namespace UniformOddZeta

/-- The gap has no log-bound or analytic hypotheses. -/
theorem uniform_gap (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (g : ℝ) :
    3419 / 1000000 < arithmeticRate (ratio r) g - analyticRate (ratio r) := by
  obtain ⟨h1, h2, h3', h4⟩ := logBounds
  exact rate_margin (ratio r) g (ratio_spec r hr h3).1 h1 h2 h3' h4

theorem incompatible_estimates (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (g R : ℝ) (hlo : arithmeticRate (ratio r) g - 1 / 1000 ≤ R)
    (hhi : R ≤ analyticRate (ratio r) + 1 / 1000) : False := by
  linarith only [uniform_gap r hr h3 g, hlo, hhi]

#print axioms UniformOddZeta.uniform_gap
#print axioms UniformOddZeta.incompatible_estimates

end UniformOddZeta
