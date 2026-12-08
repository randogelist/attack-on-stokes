import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_05.TaylorAbsorptionProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_PARAMETER_ADMISSION.supplication_05.DigitGrowthProvider_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.LINEAR_SUB_PACKAGE_MAIN

/-! Scoped KX03 Taylor construction. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

/-- KX03 is supplied from the aligned KX01 and KX02 outputs. All internal
analytic conditions are derived using actual signed series, polynomial
induction and maximal-digit growth. No new local research premise. -/
theorem kx03_native : KX03IsolationBridge := by
  intro h₁ h₂
  exact kx03_of_band_and_taylor h₁.summability h₂
    (kx03_taylor_small_from_growth h₁.summability
      kx01_maximal_digit_growth_candidate)

end NumberTheory.FrontdoorSpecialisation2.Kings
