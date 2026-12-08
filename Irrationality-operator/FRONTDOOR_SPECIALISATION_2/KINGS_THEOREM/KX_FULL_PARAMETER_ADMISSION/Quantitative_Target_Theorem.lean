import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.«main-endpoints».NativeProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_06.PairwiseDigitBounds_uncompiled

/-! Isolated stronger KX01 work target. The public aligned KX01Endpoint
and all other KX nodes are unchanged. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor

/-- Detailed KX01: admission, summability, full-digit bounds and growth. -/
theorem KX01_quantitative_native : KX01 :=
  kx01_native_candidate

/-- Uniform decay of the actual difference scale, ready for KX03. -/
theorem kx01_difference_growth (b N : ℕ)
    (hb : 2 ≤ b) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ c d : FrontdoorCode b 1,
      (|(d.val j : ℝ) - (c.val j : ℝ)| / (denom b (j+1) : ℝ)) *
        (N : ℝ)^(2*(j+1)) < ε :=
  kx01_difference_growth_of_maximal KX01_quantitative_native.growth b N hb hN ε hε

end NumberTheory.FrontdoorSpecialisation2.Kings
