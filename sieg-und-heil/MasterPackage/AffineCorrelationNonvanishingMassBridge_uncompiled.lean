import MasterPackage.AffineCorrelationNonvanishingDefinitions_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineCorrelationNonvanishingMassBridge

open MasterPackage.ChallengerDefinitions
open MasterPackage.AffineCorrelationNonvanishingDefinitions
open MasterPackage.AffinePrimePowerNativeBoundV32
open MasterPackage.AffinePrimePowerStrippingV31

/--
Positive upper weighted correlation mass, together with the V32
prime-power contamination estimate, gives positive prime-only mass along
arbitrarily large cutoffs.
-/
theorem positive_upper_mass_to_cofinal_prime_mass
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (δ : ℝ) (hδ : 0 < δ)
    (hMass : ∀ N : ℕ, ∃ X : ℕ,
      N ≤ X ∧ 1 ≤ X ∧
        δ ≤ S.weightedCorrelation X / (X : ℝ)) :
    ∀ N : ℕ, ∃ X : ℕ,
      N ≤ X ∧ 1 ≤ X ∧
        δ / 2 ≤ affinePrimePatternMass S 1 X / (X : ℝ) := by
  intro N
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (NATIVE_AFFINE_CONTAMINATION_VANISHES S hSlopes))
      (δ / 2) (by linarith)
  obtain ⟨X, hNX₀, hXpos, hWeighted⟩ := hMass (max N N₀)
  have hNX : N ≤ X := (le_max_left N N₀).trans hNX₀
  have hN₀X : N₀ ≤ X := (le_max_right N N₀).trans hNX₀
  have hContamDist := hN₀ X hN₀X
  have hContamAbs :
      |affinePrimePowerContamination S 1 X / (X : ℝ)| < δ / 2 := by
    simpa [Real.dist_eq] using hContamDist
  have hContamNonneg :
      0 ≤ affinePrimePowerContamination S 1 X / (X : ℝ) :=
    div_nonneg (affinePrimePowerContamination_nonneg S 1 X)
      (by positivity)
  have hContam :
      affinePrimePowerContamination S 1 X / (X : ℝ) < δ / 2 := by
    rw [abs_of_nonneg hContamNonneg] at hContamAbs
    exact hContamAbs
  have hDecomp :
      S.weightedCorrelation X =
        affinePrimePatternMass S 1 X +
          affinePrimePowerContamination S 1 X := by
    simpa [FiniteAffineSystem.weightedCorrelation, affineTailWeightedMass] using
      (affineTailWeightedMass_decomposition S 1 X)
  have hPrime :
      δ / 2 ≤ affinePrimePatternMass S 1 X / (X : ℝ) := by
    have hXreal : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    rw [hDecomp] at hWeighted
    have hWeighted' :
        δ ≤ affinePrimePatternMass S 1 X / (X : ℝ) +
          affinePrimePowerContamination S 1 X / (X : ℝ) := by
      have := hWeighted
      rw [add_div] at this
      exact this
    linarith
  exact ⟨X, hNX, hXpos, hPrime⟩

/-- The globally quantified form of the cofinal prime-mass extraction. -/
theorem AFFINE_CORRELATION_NONVANISHING_TO_COFINAL_PRIME_MASS
    (H : AFFINE_CORRELATION_NONVANISHING) :
    ∀ S : FiniteAffineSystem, S.Eligible →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ N : ℕ, ∃ X : ℕ,
          N ≤ X ∧ 1 ≤ X ∧
            δ / 2 ≤ affinePrimePatternMass S 1 X / (X : ℝ) := by
  intro S hEligible
  obtain ⟨δ, hδ, hMass⟩ := H S hEligible
  exact ⟨δ, hδ,
    positive_upper_mass_to_cofinal_prime_mass S hEligible.2.1 δ hδ hMass⟩

end MasterPackage.AffineCorrelationNonvanishingMassBridge
