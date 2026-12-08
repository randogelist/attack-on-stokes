import MasterPackage.AffineCorrelationNonvanishingMassBridge_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineCorrelationNonvanishingDickson

open MasterPackage.ChallengerDefinitions
open MasterPackage.AffineCorrelationNonvanishingDefinitions
open MasterPackage.AffineCorrelationNonvanishingMassBridge
open MasterPackage.AffinePrimePowerStrippingV31

/--
If there are no simultaneous-prime points at or beyond R, the prime-only
weighted mass stabilizes at the cutoff R.
-/
theorem primePatternMass_stabilizes_of_no_pattern
    (S : FiniteAffineSystem) (R X : ℕ) (hRX : R ≤ X)
    (hNo : ∀ n : ℕ, R ≤ n → ¬ S.PrimePatternAt n) :
    affinePrimePatternMass S 1 X = affinePrimePatternMass S 1 R := by
  classical
  unfold affinePrimePatternMass
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hRX)
  intro n hn hnot
  have hRn : R ≤ n := by
    simp only [Finset.mem_Icc] at hn hnot
    omega
  simp [hNo n hRn]

/--
The positive upper correlation hypothesis forces a prime-pattern point beyond
every radius. This is the new limsup-level weakening of the positive-limit
V32 corollary.
-/
theorem POSITIVE_UPPER_MASS_TO_COFINAL_PATTERN
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (δ : ℝ) (hδ : 0 < δ)
    (hMass : ∀ N : ℕ, ∃ X : ℕ,
      N ≤ X ∧ 1 ≤ X ∧
        δ ≤ S.weightedCorrelation X / (X : ℝ)) :
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ S.PrimePatternAt n := by
  intro R
  by_contra hNo
  push_neg at hNo
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (NATIVE_AFFINE_CONTAMINATION_VANISHES S hEligible.2.1))
      (δ / 2) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (2 * affinePrimePatternMass S 1 R / δ)
  obtain ⟨X, hXN, hXpos, hWeighted⟩ :=
    hMass (max (max N (R + 1)) (M + 1))
  have hNbase : N ≤ max (max N (R + 1)) (M + 1) :=
    le_trans (le_max_left N (R + 1)) (le_max_left _ _)
  have hRbase : R + 1 ≤ max (max N (R + 1)) (M + 1) :=
    le_trans (le_max_right N (R + 1)) (le_max_left _ _)
  have hMbase : M + 1 ≤ max (max N (R + 1)) (M + 1) :=
    le_max_right _ _
  have hNX : N ≤ X := hNbase.trans hXN
  have hRX : R ≤ X := (Nat.le_succ R).trans (hRbase.trans hXN)
  have hMX : M ≤ X := (Nat.le_succ M).trans (hMbase.trans hXN)
  have hContamDist := hN X hNX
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
  have hprefix :
      affinePrimePatternMass S 1 X =
        affinePrimePatternMass S 1 R :=
    primePatternMass_stabilizes_of_no_pattern S R X hRX hNo
  have hXreal : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hprimeLower :
      δ / 2 ≤ affinePrimePatternMass S 1 X / (X : ℝ) := by
    have hDecomp :
        S.weightedCorrelation X =
          affinePrimePatternMass S 1 X +
            affinePrimePowerContamination S 1 X := by
      simpa [FiniteAffineSystem.weightedCorrelation, affineTailWeightedMass] using
        (affineTailWeightedMass_decomposition S 1 X)
    rw [hDecomp] at hWeighted
    have hWeighted' :
        δ ≤ affinePrimePatternMass S 1 X / (X : ℝ) +
          affinePrimePowerContamination S 1 X / (X : ℝ) := by
      rw [add_div]
      exact hWeighted
    linarith
  rw [hprefix] at hprimeLower
  have hLarge : 2 * affinePrimePatternMass S 1 R / δ < (X : ℝ) := by
    exact hM.trans_le (by exact_mod_cast hMX)
  have hScaled :
      2 * affinePrimePatternMass S 1 R < (X : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp hLarge
  have hUpper :
      affinePrimePatternMass S 1 R / (X : ℝ) < δ / 2 := by
    apply (div_lt_iff₀ hXreal).2
    nlinarith
  linarith

/-- Global non-vanishing implies the literal Dickson conjecture. -/
theorem NONVANISHING_TO_DICKSON
    (H : AFFINE_CORRELATION_NONVANISHING) :
    FiniteAffineSystem.DicksonConjecture := by
  intro S hEligible R
  obtain ⟨δ, hδ, hMass⟩ := H S hEligible
  exact POSITIVE_UPPER_MASS_TO_COFINAL_PATTERN
    S hEligible δ hδ hMass R

end MasterPackage.AffineCorrelationNonvanishingDickson
