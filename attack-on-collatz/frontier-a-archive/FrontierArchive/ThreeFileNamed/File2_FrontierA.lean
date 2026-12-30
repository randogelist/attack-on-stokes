import FrontierArchive.Profile.FrontierTarget

set_option autoImplicit false

/-!
# File 2 — Our Frontier-A mathematics

This is the research-construction side of the public package.
It contains no Mazur declaration and no literature axiom.

The implementation is kept under `Internal/`; this file exposes only the
objects and estimates needed by the final equivalence proof.
-/

noncomputable section

namespace FrontierAFile

open CollatzBrutalChain
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin
open CollatzHardFrontier

/-- Cofinal smallness of the largest actual restart-failure layer. -/
abbrev FrontierA : Prop := ActualFrontier

/-- Actual harmonic mass of failure layer `k` at cutoff `N`. -/
abbrev layerMass : ℕ → ℕ → ℝ := CollatzActualProfile.layerMass

/-- Largest actual layer among the relevant finite prefix at cutoff `N`. -/
abbrev layerMax : ℕ → ℝ := CollatzActualProfile.layerMax

/-- Normalized harmonic mass of the predecessor basin of fixed target `c`. -/
abbrev basinMass : ℕ → ℕ → ℝ := CollatzDirectBasin.basinMass

/-- Fixed-target coefficient in the direct basin estimate. -/
abbrev basinCoefficient : ℕ → ℝ := CollatzDirectBasin.basinCoefficient

/-- The direct basin estimate: the fixed-target basin is controlled by the
largest restart-failure layer plus explicit geometric/harmonic tails. -/
theorem DIRECT_BASIN_BOUND
    {c : ℕ} (hc : Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤
      (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M +
      1 / DaggerMazur.H (N + 1) := by
  exact CollatzDirectBasin.DIRECT_BASIN_TERMINAL_BOUND hc N M hN hM

/-- Positive lower predecessor density forces eventual positive normalized
harmonic mass of the same fixed basin. -/
theorem POSITIVE_PREDECESSOR_DENSITY_GIVES_LOG_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N := by
  exact CollatzDirectBasin.BASIN_POSITIVE_HARMONIC_GAP hDensity

/-- A bad target with positive predecessor density forces an eventual positive
floor for `layerMax`. -/
theorem BAD_TARGET_FORCES_POSITIVE_LAYER_FLOOR
    {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N := by
  exact CollatzDirectBasin.BAD_BASIN_FORCES_LAYER_FLOOR hc hDensity

/-- Frontier A contradicts every eventual strictly positive layer floor. -/
theorem FRONTIER_A_KILLS_POSITIVE_LAYER_FLOOR
    (hFrontier : FrontierA)
    (hFloor : ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N) : False := by
  rcases hFloor with ⟨δ, hδ, N₀, hFloor⟩
  rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
  exact (not_lt_of_ge (le_of_lt (hFloor N hN))) hSmall

/-- A candidate explicit majorant must dominate every true layer and become
cofinally small at common cutoffs. -/
structure FrontierMajorantCertificate where
  U : ℕ → ℕ → ℝ
  sound : ActualLayerMajorant U
  cofinalSmall : CofinalDyadicMajorant U

/-- A sound cofinally small majorant certificate proves actual Frontier A. -/
theorem FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
    (cert : FrontierMajorantCertificate) : FrontierA := by
  exact CollatzHardFrontier.SOUND_MAJORANT_DISCHARGES_FRONTIER
    cert.U cert.sound cert.cofinalSmall

end FrontierAFile
