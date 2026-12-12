import KTheta6N.Spine.EnergyCurveBounds

/-!
# Normalization of the actual zero-mass energy

The imported pair integral uses unnormalized dθ dφ. This file defines the
corresponding normalized double-angle expression and proves its precise
factor relative to the existing energy. This is not a proof of the arcsine
pushforward, a potential bound, or logarithmic integrability.
-/

open MeasureTheory
open scoped BigOperators

namespace KTheta.FirstEnergy
noncomputable section

variable {ι : Type*} [Fintype ι]

def probabilityPairInt (γ : ι → ℝ → ℂ) (f : ℂ → ℂ → ℝ) (k l : ι) : ℝ :=
  Stage3.Arch.ZeroMass.pairInt γ f k l / (2 * Real.pi)^2

def probabilityEnergy (s : ι → ℝ) (γ : ι → ℝ → ℂ) (f : ℂ → ℂ → ℝ) : ℝ :=
  ∑ k, ∑ l, s k * s l * probabilityPairInt γ f k l

/-- Exact algebraic conversion of the two unnormalized angle integrations. -/
theorem probabilityEnergy_eq (s : ι → ℝ) (γ : ι → ℝ → ℂ) (f : ℂ → ℂ → ℝ) :
    probabilityEnergy s γ f = Stage3.Arch.ZeroMass.energy s γ f / (2 * Real.pi)^2 := by
  classical
  simp only [probabilityEnergy, probabilityPairInt, Stage3.Arch.ZeroMass.energy,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem probabilityEnergy_nonpos (s : ι → ℝ) (γ : ι → ℝ → ℂ)
    (f : ℂ → ℂ → ℝ) (h : Stage3.Arch.ZeroMass.energy s γ f ≤ 0) :
    probabilityEnergy s γ f ≤ 0 := by
  rw [probabilityEnergy_eq]
  exact div_nonpos_of_nonpos_of_nonneg h (sq_nonneg (2 * Real.pi))

/-- For the actual custom curves only the analytic pair premises remain. -/
theorem actual_probability_energy_nonpos (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ) (eps : ℝ)
    (hint : ∀ k l, Integrable
      (fun p : ℝ × ℝ => Real.log ‖MoEnergyAmend.atomCurve n x eps k p.1 -
        MoEnergyAmend.atomCurve n x eps l p.2‖)
      (Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc))
    (hae : ∀ k l, ∀ᵐ p ∂(Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc),
      MoEnergyAmend.atomCurve n x eps k p.1 ≠ MoEnergyAmend.atomCurve n x eps l p.2) :
    probabilityEnergy (MoEnergyAmend.signedWeight n) (MoEnergyAmend.atomCurve n x eps)
      (fun z w => Real.log ‖z-w‖) ≤ 0 := by
  apply probabilityEnergy_nonpos
  exact MoEnergyAmend.actual_atoms_energy_nonpos n hn x eps (curveBound n x eps)
    (atomCurve_bound n x eps) hint hae

end
end KTheta.FirstEnergy
