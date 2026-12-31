import CollatzDeltaOne.PotentialImprovement.Spine.ParametricPrimitive
import CollatzDeltaOne.PotentialImprovement.Spine.AnalyticTangent

open MeasureTheory intervalIntegral

namespace CollatzDeltaOne.PotentialImprovement

theorem parametricIntegral (U S V : ℝ → ℝ) (a b s g : ℝ)
    (hab : a ≤ b)
    (hU : ∀ x ∈ Set.uIcc a b, HasDerivAt U (V x) x)
    (hV : ∀ x ∈ Set.Icc a b, V x ≤ 0)
    (hS : ∀ x ∈ Set.Icc a b, s+g*(U a-U x) ≤ S x)
    (hi : IntervalIntegrable (fun x => S x*(-V x)) volume a b)
    (hj : IntervalIntegrable (fun x => (s+g*(U a-U x))*(-V x)) volume a b) :
    s*(U a-U b)+g/2*(U a-U b)^2 ≤
      ∫ x in a..b, S x*(-V x) := by
  have hm := intervalIntegral.integral_mono_on hab hj hi
    (fun x hx => mul_le_mul_of_nonneg_right (hS x hx) (neg_nonneg.mpr (hV x hx)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => parametricPrimitive U a x s g (V x) (hU x hx)) hj
  rw [he] at hm
  simpa only [sub_self, mul_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, sub_zero] using hm

end CollatzDeltaOne.PotentialImprovement
