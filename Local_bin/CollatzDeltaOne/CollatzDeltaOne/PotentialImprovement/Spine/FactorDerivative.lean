import CollatzDeltaOne.PotentialImprovement.Spine.LogDerivativeProduct

namespace CollatzDeltaOne.PotentialImprovement

theorem linearFactorDerivative (w k : ℝ) (hw : 0 < w) (hk : 0 < k) :
    HasDerivAt (fun x : ℝ => 1+w*x)
      (w/(1+w*k)*(1+w*k)) k := by
  have hn : 1+w*k ≠ 0 := by positivity
  have h := (hasDerivAt_const k (1:ℝ)).add ((hasDerivAt_id k).const_mul w)
  convert h using 1 <;> field_simp <;> ring

theorem ratioFactorDerivative (w k : ℝ) (hw : 0 < w) (hk : 0 < k) :
    HasDerivAt (fun x : ℝ => (1+w*x)/(w*x))
      ((-1/(k*(1+w*k)))*((1+w*k)/(w*k))) k := by
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hn : 1+w*k ≠ 0 := by positivity
  have h := (hasDerivAt_const k (1:ℝ)).add ((hasDerivAt_id k).const_mul w)
  have hd := (hasDerivAt_id k).const_mul w
  have hq := h.div hd (mul_ne_zero hw0 hk0)
  convert hq using 1 <;> field_simp <;> ring

end CollatzDeltaOne.PotentialImprovement
