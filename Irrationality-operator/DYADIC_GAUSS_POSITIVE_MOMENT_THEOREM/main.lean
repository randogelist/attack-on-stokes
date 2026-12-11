import DYADIC_GAUSS_POSITIVE_MOMENT_THEOREM.Spine.WeightProfile

/-!
# DYADIC_GAUSS_POSITIVE_MOMENT_THEOREM

First A-Tier bridge: the ordinary undeformed boundary is a valid generic
weight profile. The main positive-moment and finite Gauss-compression layers
are built on this interface; no zero-digit FrontdoorCode is introduced.
-/

namespace NumberTheory.DyadicGaussPositiveMoment

/-- The baseline profile required by the odd-zeta boundary specialization
exists in the same cubic-summable profile class used by the moment spine. -/
theorem baseline_weight_profile_bridge :
    ∃ W : WeightProfile, ∀ n : ℕ, W.weight (n + 1) = 1 := by
  exact ⟨baselineWeightProfile, baselineWeightProfile_weight⟩

end NumberTheory.DyadicGaussPositiveMoment
