import FrontierArchive.ThreeFile.Collatz
import FrontierArchive.ThreeFile.DirectBasinClosure

set_option autoImplicit false

/-!
# Frontier A: our construction

This is the public mathematics file.  It exposes the actual restart-layer
observable, the fixed-target predecessor-density interface, and the five-step
reduction from a hypothetical Collatz counterexample to an eventual positive
floor for the Frontier-A layer maximum.

The implementation lemmas live under `Internal/`; this file is the complete
public theorem surface for that machinery.
-/

noncomputable section
open Filter

namespace CollatzFrontierA

open CollatzProblem
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin

/-- The actual Frontier-A statement. -/
abbrev FrontierA : Prop := ActualFrontier

/-- Fixed-target predecessor-density statement supplied by the Mazur input. -/
abbrev MazurPredecessorDensity : Prop := ActualPredecessorDensity

/-- Failure of ordinary Collatz produces an eligible bad target. -/
theorem STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
    (hNot : ¬ CollatzProblem.Collatz) :
    ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  exact BAD_HAS_ELIGIBLE_TARGET n hn

/-- Mazur's fixed-target statement gives positive lower density for the basin. -/
theorem STEP2_MAZUR_GIVES_POSITIVE_PREDECESSOR_DENSITY
    (hMazur : MazurPredecessorDensity)
    {c : ℕ} (hc : Bad c) (hc3 : c % 3 ≠ 0) :
    DaggerMazur.PosLowerDensity (Predecessor c) :=
  hMazur c hc.1 hc3

/-- Positive lower natural density gives eventual positive harmonic basin mass. -/
theorem STEP3_DENSITY_GIVES_POSITIVE_BASIN_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N :=
  BASIN_POSITIVE_HARMONIC_GAP hDensity

/-- Direct square-root restart geometry bounds the same basin by terminal layers. -/
theorem STEP4_DIRECT_BASIN_UPPER_BOUND
    {c : ℕ} (hc : Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤
      (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M +
      1 / DaggerMazur.H (N + 1) :=
  DIRECT_BASIN_TERMINAL_BOUND hc N M hN hM

/-- Hence a counterexample plus Mazur forces an eventual positive Frontier floor. -/
theorem STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
    (hMazur : MazurPredecessorDensity)
    (hNot : ¬ CollatzProblem.Collatz) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N :=
  COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR hMazur hNot

end CollatzFrontierA
