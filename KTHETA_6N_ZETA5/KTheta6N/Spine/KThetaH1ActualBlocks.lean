import KTheta6N.Spine.KThetaH1UnscaledCircle
import KTheta6N.Spine.EnergyBlockExpansion

/-!
Paper-aligned interface between the actual signed-energy blocks and H1.
All analytic pair-integrability, noncollision, and block-comparison statements
are explicit hypotheses.  This is an uncompiled Lean candidate.
-/

open Filter Finset MeasureTheory
open scoped BigOperators

namespace KTheta.H1ActualBlocks
noncomputable section

def radius (n : ℕ) : ℝ := ((8 * (n : ℝ)) ^ 2)⁻¹

/-- These are the exact three comparisons needed after expanding the signed
energy.  They use the actual frozen atoms and their actual energy blocks. -/
structure BlockCertificate (n : ℕ) (x : Fin (6*n) → ℝ)
    (U : ℝ → ℝ) (I : ℝ) : Prop where
  integrable : ∀ k l, Integrable
    (fun p : ℝ × ℝ => Real.log ‖MoEnergyAmend.atomCurve n x (radius n) k p.1 -
      MoEnergyAmend.atomCurve n x (radius n) l p.2‖)
    (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc)
  noncollision : ∀ k l, ∀ᵐ p ∂(Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc),
    MoEnergyAmend.atomCurve n x (radius n) k p.1 ≠
      MoEnergyAmend.atomCurve n x (radius n) l p.2
  node_lower :
    2 * Real.log (Matrix.vandermonde (fun j => (x j)^2)).det -
        12*(n:ℝ)*Real.log (8*(n:ℝ)) ≤
      64*(n:ℝ)^2 * SecondEnergy.nodeBlock n x (radius n)
  cross_upper :
    8*(n:ℝ) * SecondEnergy.nodeComparisonBlock n x (radius n) ≤
      (∑ i, U ((x i)^2)) + (189/40 : ℝ)
  comparison_lower :
    I ≤ SecondEnergy.comparisonBlock n x (radius n)

/-- The exact node/cross/comparison bounds and the signed-energy inequality
imply the paper's unscaled interaction estimate. -/
theorem pointwise_unscaled_of_actual_blocks (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ) (U : ℝ → ℝ) (I : ℝ)
    (hcert : BlockCertificate n x U I) :
    2 * Real.log (Matrix.vandermonde (fun j => (x j)^2)).det ≤
      16*(n:ℝ)*(∑ i, U ((x i)^2)) - 64*(n:ℝ)^2*I +
        12*(n:ℝ)*Real.log (8*(n:ℝ)) + 76*(n:ℝ) := by
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have henergy := SecondEnergy.node_comparison_inequality n hn x (radius n)
    hcert.integrable hcert.noncollision
  have hscaled := mul_le_mul_of_nonneg_left henergy
    (show (0:ℝ) ≤ 64*(n:ℝ)^2 by positivity)
  have hcross := mul_le_mul_of_nonneg_left hcert.cross_upper
    (show (0:ℝ) ≤ 16*(n:ℝ) by positivity)
  have hcomparison := mul_le_mul_of_nonneg_left hcert.comparison_lower
    (show (0:ℝ) ≤ 64*(n:ℝ)^2 by positivity)
  nlinarith only [hcert.node_lower, hscaled, hcross, hcomparison, hn0]

/-- Supplying these exact block bounds eventually for every permitted
configuration gives the exact unscaled interface. -/
theorem unscaled_of_eventual_actual_blocks (U : ℝ → ℝ) (I : ℝ)
    (hcert : ∀ᶠ n : ℕ in atTop, ∀ x : Fin (6*n) → ℝ,
      (∀ i, 0 < x i) →
      (Matrix.vandermonde (fun j => (x j)^2)).det ≠ 0 →
      BlockCertificate n x U I) :
    H1UnscaledCircle.UnscaledCircleInteractionBound U I := by
  filter_upwards [hcert, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro x hx hd
  exact pointwise_unscaled_of_actual_blocks n (by omega) x U I (hn x hx hd)

end
end KTheta.H1ActualBlocks
