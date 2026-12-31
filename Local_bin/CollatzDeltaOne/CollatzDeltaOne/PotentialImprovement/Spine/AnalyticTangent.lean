import CollatzDeltaOne.PotentialImprovement.Spine.Directed

open MeasureTheory intervalIntegral

namespace CollatzDeltaOne.PotentialImprovement

theorem tangentIntegral (s : ℝ → ℝ) (a b v g : ℝ)
    (hab : a ≤ b)
    (hs : IntervalIntegrable s volume a b)
    (hline : ∀ x ∈ Set.Icc a b, v + g*(b-x) ≤ s x) :
    (b-a)*v + (b-a)^2*g/2 ≤ ∫ x in a..b, s x := by
  have hc : Continuous (fun x : ℝ => v + g*(b-x)) := by fun_prop
  have hi := hc.intervalIntegrable a b
  have hm := intervalIntegral.integral_mono_on hab hi hs hline
  have he : (∫ x in a..b, v + g*(b-x)) =
      (b-a)*v + (b-a)^2*g/2 := by
    rw [intervalIntegral.integral_add
      (continuous_const.intervalIntegrable a b)
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable a b)
        (continuous_id.intervalIntegrable a b),
      intervalIntegral.integral_const, integral_id]
    simp [smul_eq_mul]
    ring
  rw [he] at hm
  exact hm

end CollatzDeltaOne.PotentialImprovement
