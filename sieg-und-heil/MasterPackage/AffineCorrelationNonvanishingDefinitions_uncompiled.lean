import MasterPackage.AffinePrimePowerNativeBoundV32

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.AffineCorrelationNonvanishingDefinitions

open MasterPackage.ChallengerDefinitions

/--
Positive upper correlation mass: a fixed positive proportion of the cutoff
is attained along arbitrarily large cutoffs. The lower bound may depend on S.
-/
def PositiveUpperCorrelationMass (S : FiniteAffineSystem) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ N : ℕ, ∃ X : ℕ,
      N ≤ X ∧ 1 ≤ X ∧
        δ ≤ S.weightedCorrelation X / (X : ℝ)

/--
The affine non-vanishing input proposed as the intermediate target between
weighted affine correlations and qualitative simultaneous-prime existence.
-/
def AFFINE_CORRELATION_NONVANISHING : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible →
    PositiveUpperCorrelationMass S

/-- The non-vanishing condition is weaker than a prescribed positive limit. -/
theorem positive_limit_implies_positive_upper_mass
    (S : FiniteAffineSystem) (σ : ℝ) (hσ : 0 < σ)
    (hlim : Tendsto
      (fun X : ℕ => S.weightedCorrelation X / (X : ℝ))
      atTop (𝓝 σ)) :
    PositiveUpperCorrelationMass S := by
  refine ⟨σ / 2, by linarith, ?_⟩
  intro N
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim)
    (σ / 2) (by linarith)
  let X := max (max N N₀) 1
  have hNX : N ≤ X := by
    exact le_trans (le_max_left N N₀)
      (le_trans (le_max_left (max N N₀) 1) le_rfl)
  have hN₀X : N₀ ≤ X := by
    exact le_trans (le_max_right N N₀)
      (le_trans (le_max_left (max N N₀) 1) le_rfl)
  have hXpos : 1 ≤ X :=
    le_trans (le_max_right (max N N₀) 1) le_rfl
  have hdist := hN₀ X hN₀X
  have h' : |S.weightedCorrelation X / (X : ℝ) - σ| < σ / 2 := by
    simpa [Real.dist_eq] using hdist
  have hlow : σ / 2 < S.weightedCorrelation X / (X : ℝ) := by
    linarith [(abs_lt.mp h').1]
  exact ⟨X, hNX, hXpos, le_of_lt hlow⟩

end MasterPackage.AffineCorrelationNonvanishingDefinitions
