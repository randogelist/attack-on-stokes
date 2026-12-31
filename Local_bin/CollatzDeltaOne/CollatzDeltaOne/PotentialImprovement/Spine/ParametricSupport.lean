import CollatzDeltaOne.PotentialImprovement.Spine.ParametricMargin

namespace CollatzDeltaOne.PotentialImprovement

theorem parametricSupport {U F : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b)
    (hc : ContinuousOn (fun x => F x - m * U x) (Set.Icc a b))
    (hDiff : DifferentiableOn ℝ (fun x => F x - m * U x) (Set.Ioo a b))
    (hd : ∀ x ∈ Set.Ioo a b,
      deriv (fun y => F y - m * U y) x ≤ 0) :
    F b ≤ F a + m * (U b - U a) := by
  have hi : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    (by simpa only [hi] using hDiff) (by simpa only [hi] using hd)
  have h := hm (show a ∈ Set.Icc a b from ⟨le_rfl,hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab,le_rfl⟩) hab
  dsimp at h
  linarith

theorem parametricDerivativeSign (u r m : ℝ)
    (hu : u ≤ 0) (hr : m ≤ r) :
    u*r-m*u ≤ 0 := by
  have h := mul_nonpos_of_nonpos_of_nonneg hu (sub_nonneg.mpr hr)
  nlinarith

end CollatzDeltaOne.PotentialImprovement
