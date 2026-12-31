import CollatzDeltaOne.PotentialImprovement.Spine.ParametricSupport

namespace CollatzDeltaOne.PotentialImprovement

theorem supportAssembly (U F R : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b)
    (hU : ∀ x ∈ Set.Icc a b, HasDerivAt U (deriv U x) x)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (deriv U x * R x) x)
    (hneg : ∀ x ∈ Set.Icc a b, deriv U x ≤ 0)
    (hR : ∀ x ∈ Set.Icc a b, R a ≤ R x) :
    F b ≤ F a + R a * (U b - U a) := by
  have hd : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun y => F y - R a * U y)
        (deriv U x * R x - R a * deriv U x) x := by
    intro x hx
    exact (hF x hx).sub ((hU x hx).const_mul (R a))
  apply parametricSupport hab
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x ⟨hx.1.le,hx.2.le⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    have hm : x ∈ Set.Icc a b := ⟨hx.1.le,hx.2.le⟩
    rw [(hd x hm).deriv]
    exact parametricDerivativeSign _ _ _ (hneg x hm) (hR x hm)

end CollatzDeltaOne.PotentialImprovement
