import CollatzDeltaOne.PotentialImprovement.Spine.FactoredDerivativeBatch

namespace CollatzDeltaOne.PotentialImprovement

set_option backward.isDefEq.respectTransparency false in
theorem parametricPrimitive (U : ℝ → ℝ) (a x s g v : ℝ)
    (hu : HasDerivAt U v x) :
    HasDerivAt (fun t => s*(U a-U t)+g/2*(U a-U t)^2)
      ((s+g*(U a-U x))*(-v)) x := by
  have hd := (hasDerivAt_const x (U a)).sub hu
  have h := (hd.const_mul s).add ((hd.pow 2).const_mul (g/2))
  have he : s*(0-v)+(g/2)*((2:ℝ)*(U a-U x)^(2-1)*(0-v)) =
      (s+g*(U a-U x))*(-v) := by ring
  rw [← he]
  exact h

end CollatzDeltaOne.PotentialImprovement
