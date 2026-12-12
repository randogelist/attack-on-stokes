import Mathlib

/-!
# A uniform bound for the twelfth Bernoulli polynomial

Writing u = x(1 − x) makes all nonconstant coefficients positive.
Bounding u by 1/4 suffices on the entire unit interval.
-/

noncomputable section
namespace BKQ

def emB12 (x : ℝ) : ℝ :=
  x ^ 12 - 6 * x ^ 11 + 11 * x ^ 10 - (33 / 2) * x ^ 8 + 22 * x ^ 6 -
    (33 / 2) * x ^ 4 + 5 * x ^ 2 - 691 / 2730

theorem emB12_bound (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |emB12 x| ≤ 1 / 3 := by
  let u := x * (1 - x)
  have hu : 0 ≤ u := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hq : u ≤ 1 / 4 := by
    unfold u
    nlinarith only [sq_nonneg (x - 1 / 2)]
  have he : emB12 x = -691 / 2730 +
      (5 * u ^ 2 + 10 * u ^ 3 + (17 / 2) * u ^ 4 + 4 * u ^ 5 + u ^ 6) := by
    unfold emB12 u
    ring
  rw [he, abs_le]
  constructor
  · have hpos : 0 ≤ 5 * u ^ 2 + 10 * u ^ 3 + (17 / 2) * u ^ 4 + 4 * u ^ 5 + u ^ 6 :=
      by positivity
    linarith only [hpos]
  · have h2 := pow_le_pow_left₀ hu hq 2
    have h3 := pow_le_pow_left₀ hu hq 3
    have h4 := pow_le_pow_left₀ hu hq 4
    have h5 := pow_le_pow_left₀ hu hq 5
    have h6 := pow_le_pow_left₀ hu hq 6
    norm_num at h2 h3 h4 h5 h6
    linarith only [h2, h3, h4, h5, h6]

end BKQ
end
