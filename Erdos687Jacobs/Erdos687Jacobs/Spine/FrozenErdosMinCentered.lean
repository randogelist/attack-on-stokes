import Erdos687Jacobs.Spine.D90Attempt

/-!
# FROZEN_ERDOS_MIN — exact centered-budget interface

This module is a finite algebraic normalization of the existing
PAP-687 occupancy budget.  It does not estimate the discrepancy.
-/ 

namespace Erdos687Jacobs.Spine

/-- The selected large-prime harmonic mass for a fixed cutoff. -/
def frozenErdosMinHarmonicMass (x : ℕ) (I : D90UnionBoundInput) : ℝ :=
  ∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x), (1 : ℝ) / (p : ℝ)

/-- The initial small-prime survivor population, viewed in ℝ. -/
def frozenErdosMinPopulation
    (x : ℕ) (I : D90UnionBoundInput) (a : ℕ → ℕ) : ℝ :=
  ((d90UnionBoundInitialSurvivors I.bound I.cutoff x a).card : ℝ)

/-- The total selected large-prime occupancy, viewed in ℝ. -/
def frozenErdosMinOccupancy
    (x : ℕ) (I : D90UnionBoundInput) (a : ℕ → ℕ) : ℝ :=
  ∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x),
    ((d90UnionBoundResidueHits
      (d90UnionBoundInitialSurvivors I.bound I.cutoff x a) a p).card : ℝ)

/-- The exact centered discrepancy: occupancy minus its harmonic
uniform-density main term. -/
def frozenErdosMinCenteredDiscrepancy
    (x : ℕ) (I : D90UnionBoundInput) (a : ℕ → ℕ) : ℝ :=
  frozenErdosMinOccupancy x I a -
    frozenErdosMinPopulation x I a * frozenErdosMinHarmonicMass x I

/-- The selected-residue discrepancy at one large prime. -/
def frozenErdosMinPrimeDeviation
    (x : ℕ) (I : D90UnionBoundInput) (a : ℕ → ℕ) (p : ℕ) : ℝ :=
  ((d90UnionBoundResidueHits
      (d90UnionBoundInitialSurvivors I.bound I.cutoff x a) a p).card : ℝ) -
    frozenErdosMinPopulation x I a / (p : ℝ)

/-- The global centered discrepancy is exactly the sum of the
individual selected-residue deviations. -/
theorem frozenErdosMinCentered_eq_sum_primeDeviation
    (x : ℕ) (I : D90UnionBoundInput) (a : ℕ → ℕ) :
    frozenErdosMinCenteredDiscrepancy x I a =
      ∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x),
        frozenErdosMinPrimeDeviation x I a p := by
  unfold frozenErdosMinCenteredDiscrepancy
    frozenErdosMinOccupancy frozenErdosMinHarmonicMass
    frozenErdosMinPrimeDeviation
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- Exact algebraic equivalence between the strict occupancy budget
and the centered discrepancy budget.  No estimate for the discrepancy
or for the survivor population is assumed. -/
theorem frozenErdosMin_centeredBudget_iff
    (x : ℕ) (hx : 2 ≤ x) (I : D90UnionBoundInput) (a : ℕ → ℕ) :
    (∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x),
      (d90UnionBoundResidueHits
        (d90UnionBoundInitialSurvivors I.bound I.cutoff x a) a p).card) <
        (d90UnionBoundInitialSurvivors I.bound I.cutoff x a).card
      ↔
    frozenErdosMinCenteredDiscrepancy x I a <
      (1 - frozenErdosMinHarmonicMass x I) *
        frozenErdosMinPopulation x I a := by
  constructor
  · intro h
    have hReal :
        (∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x),
          ((d90UnionBoundResidueHits
            (d90UnionBoundInitialSurvivors I.bound I.cutoff x a) a p).card : ℝ))
          <
        ((d90UnionBoundInitialSurvivors I.bound I.cutoff x a).card : ℝ) := by
      exact_mod_cast h
    have hOcc :
        frozenErdosMinOccupancy x I a <
          frozenErdosMinPopulation x I a := by
      simpa [frozenErdosMinOccupancy, frozenErdosMinPopulation] using hReal
    rw [frozenErdosMinCenteredDiscrepancy]
    linarith
  · intro h
    have hOcc :
        frozenErdosMinOccupancy x I a <
          frozenErdosMinPopulation x I a := by
      rw [frozenErdosMinCenteredDiscrepancy] at h
      linarith
    have hReal :
        (∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x),
          ((d90UnionBoundResidueHits
            (d90UnionBoundInitialSurvivors I.bound I.cutoff x a) a p).card : ℝ))
          <
        ((d90UnionBoundInitialSurvivors I.bound I.cutoff x a).card : ℝ) := by
      simpa [frozenErdosMinOccupancy, frozenErdosMinPopulation] using hOcc
    exact_mod_cast hReal

/-- The centered budget is available uniformly exactly when the
original PAP-687 budget is available uniformly. -/
theorem frozenErdosMin_uniformCenteredBudget_iff
    (I : D90UnionBoundInput) :
    D90UnionBoundBudget I ↔
      ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
        frozenErdosMinCenteredDiscrepancy x I a <
          (1 - frozenErdosMinHarmonicMass x I) *
            frozenErdosMinPopulation x I a := by
  constructor
  · intro h x hx a
    exact (frozenErdosMin_centeredBudget_iff x hx I a).1 (h x hx a)
  · intro h x hx a
    exact (frozenErdosMin_centeredBudget_iff x hx I a).2 (h x hx a)


/-- Any uniform centered-discrepancy estimate with the exact strict
margin constructs the existing PAP-687 carrier. -/
def pap687_of_centeredBudget
    (I : D90UnionBoundInput)
    (h : ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
      frozenErdosMinCenteredDiscrepancy x I a <
        (1 - frozenErdosMinHarmonicMass x I) *
          frozenErdosMinPopulation x I a) : PAP687 where
  initial := I
  primeResidueBudget :=
    (frozenErdosMin_uniformCenteredBudget_iff I).2 h

end Erdos687Jacobs.Spine
