import AttackOnCollatz.DynamicsFinite
import AttackOnCollatz.NativeClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Remaining scalar estimate. This contains no orbit minimum, parity row,
coalescence event, or dynamical correlation. The only arithmetic datum is
the prime count, controlled by PrimeCountLower. -/
def DynamicsScaleAbsorption : Prop :=
  PrimeCountLower → ∀ C K : ℝ, 0 < C → 0 < K →
    ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∃ u : ℕ, 0 < u ∧ 2 ^ (100 * u) ≤ X ∧
        dynamicsBudget X (windowLength X) u C K ≤ A * rate X

theorem shiftDisagreement_of_scale (hScale : DynamicsScaleAbsorption)
    (hCoal : Coalescence2026) (hSieve : PrimeResidueUpper) (hCount : PrimeCountLower) :
    ShiftDisagreementControl := by
  obtain ⟨C, K, hC, hK, hfin⟩ := finite_dynamics_of_coalescence hCoal hSieve
  obtain ⟨A, hA, X₀, hX₀, hsc⟩ := hScale hCount C K hC hK
  refine ⟨A, hA, X₀, hX₀, ?_⟩
  intro X hX
  obtain ⟨u, hu, hpow, hb⟩ := hsc X hX
  have h2 : 2 ≤ X := by omega
  have hH : 0 < windowLength X := by unfold windowLength; omega
  exact (hfin X (windowLength X) u h2 hH hu hpow).trans hb

theorem dynamicsAdapter_of_scale (hScale : DynamicsScaleAbsorption) :
    DynamicsAdapter := by
  intro hCoal _ hSieve hCount
  exact shiftDisagreement_of_scale hScale hCoal hSieve hCount

/-- The new receiving theorem replaces the general DynamicsAdapter premise
by an elementary scalar absorption premise. Arithmetic smoothing is still
explicitly open; this is a source candidate, not an admitted theorem. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_finite_dynamics
    (hRH : RiemannHypothesis)
    (hCoal : Coalescence2026)
    (hSieve : PrimeResidueUpper) (hCount : PrimeCountLower)
    (hSelberg : SelbergFromRH) (hCheb : ChebyshevFromRH)
    (hScale : DynamicsScaleAbsorption) (hArithmetic : ArithmeticAdapter) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_native_finite hRH hCoal hSieve hCount
    hSelberg hCheb (dynamicsAdapter_of_scale hScale) hArithmetic

end AttackOnCollatz
