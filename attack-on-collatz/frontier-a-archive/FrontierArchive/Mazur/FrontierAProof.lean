import FrontierArchive.Profile.DirectBasinClosure

set_option autoImplicit false

/-!
# Frontier A + Mazur => Collatz

This file isolates the theorem-level proof.  The Mazur predecessor-density
statement is an explicit theorem parameter, not a project axiom.  Tao is not
used in this dependency cone.

Frontier A is the actual max-layer cofinal-smallness statement
`CollatzActualProfile.ActualFrontier`.
-/

noncomputable section
open Filter

namespace CollatzFrontierAProof

open CollatzBrutalChain
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin

/-- Publication name for the actual Frontier-A statement. -/
abbrev FrontierA : Prop := ActualFrontier

/-- Exact fixed-target predecessor-density interface supplied by Mazur's theorem. -/
abbrev MazurPredecessorDensity : Prop := ActualPredecessorDensity

/-- Step 1: failure of Collatz produces a bad target not divisible by 3. -/
theorem STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
    (hNot : ¬ Collatz) :
    ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  exact BAD_HAS_ELIGIBLE_TARGET n hn

/-- Step 2: Mazur gives positive lower natural density for the predecessor basin. -/
theorem STEP2_MAZUR_GIVES_POSITIVE_PREDECESSOR_DENSITY
    (hMazur : MazurPredecessorDensity)
    {c : ℕ} (hc : Bad c) (hc3 : c % 3 ≠ 0) :
    DaggerMazur.PosLowerDensity (Predecessor c) :=
  hMazur c hc.1 hc3

/-- Step 3: positive lower natural density transfers to an eventual positive
normalized harmonic mass for the same fixed predecessor basin. -/
theorem STEP3_DENSITY_GIVES_POSITIVE_BASIN_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N :=
  BASIN_POSITIVE_HARMONIC_GAP hDensity

/-- Step 4: exact direct-basin estimate from the square-root restart geometry. -/
theorem STEP4_DIRECT_BASIN_UPPER_BOUND
    {c : ℕ} (hc : Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤
      (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M +
      1 / DaggerMazur.H (N + 1) :=
  DIRECT_BASIN_TERMINAL_BOUND hc N M hN hM

/-- Step 5: under Mazur, any Collatz counterexample forces a fixed eventual
positive floor for the Frontier-A maximal layer. -/
theorem STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
    (hMazur : MazurPredecessorDensity)
    (hNot : ¬ Collatz) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N :=
  COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR hMazur hNot

/-- Step 6: Frontier A contradicts the eventual positive layer floor. -/
theorem FRONTIER_A_MAZUR_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensity)
    (hFrontierA : FrontierA) : Collatz :=
  ACTUAL_FRONTIER_PREDECESSOR_CLOSURE hFrontierA hMazur

/-- The reverse implication is purely arithmetic: if Collatz holds, every bad
layer is empty, hence Frontier A holds.  Therefore Mazur gives the exact
Frontier-A/Collatz equivalence. -/
theorem FRONTIER_A_IFF_COLLATZ
    (hMazur : MazurPredecessorDensity) :
    FrontierA ↔ Collatz :=
  ACTUAL_FRONTIER_IFF_COLLATZ_NO_TAO hMazur

end CollatzFrontierAProof
