import AttackOnCollatz.WindowVariance
import AttackOnCollatz.BalancedPeriodicity

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- The arithmetic budget contains no orbit minima or sampling law. -/
def arithmeticBudget (X H : ℕ) : ℝ :=
  |1-chebyshevTheta X/(X : ℝ)| +
    2*primeLogDeficit X/(X : ℝ) + nonPrimeMangoldtMass X/(X : ℝ) +
    (Real.sqrt (mangoldtWindowVariance X H/((X : ℝ)*(H : ℝ)^2)) +
      (2*(H : ℝ)+1)*(1+Real.log (X : ℝ))/(X : ℝ))

/-- Still-open scalar asymptotic proof, not an axiom declaration. -/
def ArithmeticBudgetAbsorption : Prop :=
  ShortIntervalMeanSquare → PrimeChebyshevError → PrimeCountLower →
    ∃ A : ℝ, 0<A ∧ ∃ X₀ : ℕ, 16≤X₀ ∧ ∀ X : ℕ, X₀≤X →
      windowLength X < X ∧ arithmeticBudget X (windowLength X) ≤ A*rate X

theorem arithmeticAdapter_of_budget (hBudget : ArithmeticBudgetAbsorption) :
    ArithmeticAdapter := by
  intro hV hTheta hCount
  obtain ⟨A,hA,X₀,hX₀,hscale⟩ := hBudget hV hTheta hCount
  refine ⟨A,hA,X₀,hX₀,?_⟩
  intro X hX
  obtain ⟨hHX,hB⟩ := hscale X hX
  have hx : 2≤X := by omega
  have hh : 0<windowLength X := by unfold windowLength; omega
  exact (native_windowDefect_le_budget X (windowLength X) hx hh hHX).trans hB

/-- Conditional receiving theorem with two explicit scalar budgets in place
of the general dynamical and arithmetic adapter hypotheses. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_finite_budgets
    (hRH : RiemannHypothesis)
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper) (hCount : PrimeCountLower)
    (hSelberg : SelbergFromRH) (hCheb : ChebyshevFromRH)
    (hDynamicsScale : DynamicsScaleAbsorption)
    (hArithmeticScale : ArithmeticBudgetAbsorption) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_finite_dynamics hRH
    (coalescence2026_of_estimate hCoal) hSieve hCount hSelberg hCheb
    hDynamicsScale (arithmeticAdapter_of_budget hArithmeticScale)

end AttackOnCollatz
