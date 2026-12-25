import Erdos687Jacobs.Spine.FrozenErdosMinCentered

/-!
# FROZEN_ERDOS_MIN — maximal-deviation provider interface

This module isolates a sufficient maximal-discrepancy estimate.
It proves only the finite summation bridge; all pointwise bounds
and the strict aggregate margin remain explicit provider inputs.
-/ 

namespace Erdos687Jacobs.Spine

/-- A uniform envelope for the selected-residue discrepancy at p. -/
def frozenErdosMinDeviationEnvelope
    (D : ℕ → ℝ) (x : ℕ) (I : D90UnionBoundInput)
    (a : ℕ → ℕ) : Prop :=
  ∀ p ∈ d90UnionBoundLargePrimes x (I.cutoff x),
    frozenErdosMinPrimeDeviation x I a p ≤ D p

/-- The aggregate maximal-deviation budget required by the
centered PAP margin. -/
def frozenErdosMinEnvelopeBudget
    (D : ℕ → ℝ) (x : ℕ) (I : D90UnionBoundInput)
    (a : ℕ → ℕ) : Prop :=
  (∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x), D p) <
    (1 - frozenErdosMinHarmonicMass x I) *
      frozenErdosMinPopulation x I a

/-- Pointwise selected-residue deviation control sums to a
global centered-discrepancy bound. -/
theorem frozenErdosMin_centered_le_envelope
    (D : ℕ → ℝ) (x : ℕ) (I : D90UnionBoundInput)
    (a : ℕ → ℕ)
    (hpoint : frozenErdosMinDeviationEnvelope D x I a) :
    frozenErdosMinCenteredDiscrepancy x I a ≤
      ∑ p ∈ d90UnionBoundLargePrimes x (I.cutoff x), D p := by
  rw [frozenErdosMinCentered_eq_sum_primeDeviation]
  exact Finset.sum_le_sum fun p hp =>
    Finset.sum_le_sum fun _ _ => le_rfl

/-- A pointwise deviation envelope whose total is below the exact
strict margin proves the centered PAP budget at this x and assignment. -/
theorem frozenErdosMin_budget_of_envelope
    (D : ℕ → ℝ) (x : ℕ) (hx : 2 ≤ x)
    (I : D90UnionBoundInput) (a : ℕ → ℕ)
    (hpoint : frozenErdosMinDeviationEnvelope D x I a)
    (hbudget : frozenErdosMinEnvelopeBudget D x I a) :
    frozenErdosMinCenteredDiscrepancy x I a <
      (1 - frozenErdosMinHarmonicMass x I) *
        frozenErdosMinPopulation x I a := by
  exact lt_of_le_of_lt
    (frozenErdosMin_centered_le_envelope D x I a hpoint)
    hbudget

/-- Uniform envelope data constructs the existing PAP-687 carrier.
This is a provider interface, not a proof of its arithmetic fields. -/
def frozenErdosMin_of_uniformEnvelope
    (I : D90UnionBoundInput) (D : ℕ → ℝ)
    (hpoint : ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
      frozenErdosMinDeviationEnvelope D x I a)
    (hbudget : ∀ x (hx : 2 ≤ x) (a : ℕ → ℕ),
      frozenErdosMinEnvelopeBudget D x I a) : FROZEN_ERDOS_MIN :=
  frozenErdosMin_of_centeredBudget I (by
    intro x hx a
    exact frozenErdosMin_budget_of_envelope D x hx I a
      (hpoint x hx a) (hbudget x hx a))

end Erdos687Jacobs.Spine
