import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_02.LinearDominance_uncompiled
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.supplication_03.TaylorRemainder_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Exact new KX03 endpoint, with isolation relative to the whole zero fiber. -/
def KX03 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (P : ComplexPolynomial) (c : FullCode b),
    c ∈ regularZeros b P →
    ∃ J : ℕ, ∀ d ∈ zeroFiber b P, prefixAgree J c d → d = c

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

theorem kx03_of_nodes (h₁ : KX01) (h₂ : KX02)
    (hLin : LinearDominanceFromBounds) (hTaylor : TaylorSmallFromGrowth) : KX03 :=
  kx03_of_linear_and_taylor (hLin h₁ h₂) (hTaylor h₁)

end NumberTheory.FrontdoorSpecialisation2.Kings
