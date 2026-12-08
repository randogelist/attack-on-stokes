import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.RelativeLinearProvider
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.ANALYTIC_SUB_PACKAGE_MAIN

/-! Scoped KX03 relative dominance. Prepared proof source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.Frontdoor
open scoped BigOperators

/-- KX03 relative linear dominance is now supplied by the actual upstream
summability and band contracts. Only Taylor smallness remains local. -/
theorem kx03_of_band_and_taylor (hSum : FullRangeSummability)
    (hBand : RelativeShiftBand) (hTaylor : PolynomialTaylorSmall) : KX03 :=
  KX03_CONDITIONAL_SUBCLOSURE (kx03_relative_linear_from_band hSum hBand) hTaylor

/-- Aligned receiver: no relative-linear condition remains at the KX03 boundary. -/
theorem kx03_isolation_bridge_of_taylor (hTaylor : PolynomialTaylorSmall) :
    KX03IsolationBridge := by
  intro h₁ h₂
  exact kx03_of_band_and_taylor h₁.summability h₂ hTaylor

end NumberTheory.FrontdoorSpecialisation2.Kings
