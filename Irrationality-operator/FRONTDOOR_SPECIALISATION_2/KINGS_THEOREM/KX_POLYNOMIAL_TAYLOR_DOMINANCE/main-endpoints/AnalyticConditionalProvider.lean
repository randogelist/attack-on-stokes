import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.RelativeLinearEndpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_03.TaylorSmallEndpoint
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.«main-endpoints».ConditionalProvider

/-! KX03 scoped construction. Prepared source; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

theorem kx03_of_linear_and_taylor (hLin : RelativeLinearSeparation)
    (hTaylor : PolynomialTaylorSmall) : KX03 := by
  intro b hb P c hc
  obtain ⟨N, hN, a, ha, J₁, h₁⟩ :=
    hLin b hb (polynomialGradient P c) (polynomialGradient_ne_zero hc)
  obtain ⟨J₂, h₂⟩ := hTaylor b hb P c N hN a ha
  refine ⟨max J₁ J₂, ?_⟩
  intro d hd hpre
  by_contra hne
  obtain ⟨j, hj⟩ := exists_firstDifference c d hne
  have hJ : max J₁ J₂ ≤ j := by
    by_contra h
    exact hj.2 (hpre j (Nat.lt_of_not_ge h))
  have hl := h₁ j c d ((le_max_left _ _).trans hJ) hj
  have hr := h₂ j d ((le_max_right _ _).trans hJ) hj
  have hc0 : polynomialReadout P c = 0 := hc.1
  have hd0 : polynomialReadout P d = 0 := hd
  rw [hd0, hc0, sub_self, zero_sub, norm_neg] at hr
  exact (not_lt_of_ge hl) hr

/-- The exact public KX03 endpoint, with only the two local analytic
conditions explicit. No detailed KX01/KX02 providers are imported. -/
theorem KX03_CONDITIONAL_SUBCLOSURE
    (hLinear : RelativeLinearSeparation)
    (hTaylor : PolynomialTaylorSmall) : KX03 :=
  kx03_of_linear_and_taylor hLinear hTaylor

/-- Receiver for the existing aligned KINGS spine. Supplying the local
analytic conditions discharges the public isolation bridge. -/
theorem kx03_isolation_bridge_of_local_conditions
    (hLinear : RelativeLinearSeparation)
    (hTaylor : PolynomialTaylorSmall) : KX03IsolationBridge := by
  intro _ _
  exact KX03_CONDITIONAL_SUBCLOSURE hLinear hTaylor

end NumberTheory.FrontdoorSpecialisation2.Kings
