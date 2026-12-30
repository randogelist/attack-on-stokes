import FrontierArchive.Profile.ZeroDensityClosure

set_option autoImplicit false

/-!
# Frontier A -> ordinary Collatz: compact theorem chain

This file is the publication-facing proof surface for the direct-basin route.
It deliberately separates two levels:

1. `FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ` is internal and
   contains no literature axiom of its own.  It consumes the exact
   fixed-target predecessor-density proposition as an explicit theorem input.

2. `FRONTIER_A_MAZUR_IMPLIES_COLLATZ` binds that input to the current
   `CollatzMazurLiterature.MAZUR_2026_PREDECESSOR_DENSITY` declaration.

No Tao theorem occurs in this proof chain.  The rational-rank theorem in
`Framework/RankToCollatz.lean` is not used as the closing argument here.
-/

noncomputable section

namespace CollatzFrontierAProof

open CollatzBrutalChain
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin
open CollatzHardFrontier
open CollatzZeroDensityATier

/-- Frontier A is the cofinal smallness of the largest actual restart-failure
layer: at arbitrarily late cutoffs, `layerMax` is arbitrarily small. -/
abbrev FrontierA : Prop := ActualFrontier

/-- STEP 1. A failure of ordinary Collatz supplies a bad orbit point which is
eligible for the fixed-target predecessor theorem (`3 ∤ c`). -/
theorem STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
    (hNot : ¬ Collatz) :
    ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  exact BAD_HAS_ELIGIBLE_TARGET n hn

/-- STEP 2. The fixed-target predecessor-density input applies to that bad
eligible target. -/
theorem STEP2_PREDECESSOR_DENSITY_AT_BAD_TARGET
    (hPred : ActualPredecessorDensity)
    {c : ℕ} (hc : Bad c) (hc3 : c % 3 ≠ 0) :
    DaggerMazur.PosLowerDensity (Predecessor c) :=
  hPred c hc.1 hc3

/-- STEP 3. Positive lower natural predecessor density yields an eventual
positive lower bound for the normalized harmonic mass of the same basin. -/
theorem STEP3_POSITIVE_DENSITY_GIVES_POSITIVE_LOG_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N := by
  exact MAZUR_BAD_BASIN_EVENTUALLY_POSITIVE_LOG_MASS hDensity

/-- STEP 4. Direct basin estimate.  This is the analytic/arithmetic bridge
that removes the need for a global Tao terminal-tail input. -/
theorem STEP4_DIRECT_BASIN_BOUND
    {c : ℕ} (hc : Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤
      (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M +
      1 / DaggerMazur.H (N + 1) := by
  exact DIRECT_BASIN_TERMINAL_BOUND hc N M hN hM

/-- STEP 5. Combining Steps 3 and 4: a bad target with positive predecessor
lower density forces an eventual positive floor for the maximal failure layer. -/
theorem STEP5_BAD_TARGET_FORCES_POSITIVE_LAYER_FLOOR
    {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N := by
  exact BAD_BASIN_FORCES_LAYER_FLOOR hc hDensity

/-- STEP 6. Frontier A contradicts every eventual positive layer floor. -/
theorem STEP6_FRONTIER_A_KILLS_POSITIVE_LAYER_FLOOR
    (hFrontier : FrontierA)
    (hFloor : ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N) : False := by
  rcases hFloor with ⟨δ, hδ, N₀, hFloor⟩
  rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
  exact (not_lt_of_ge (le_of_lt (hFloor N hN))) hSmall

/-- Core Frontier-A closure.  No literature theorem is hard-coded here: the
fixed-target predecessor-density result is an explicit input. -/
theorem FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
    (hFrontier : FrontierA)
    (hPred : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNot
  rcases STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET hNot with
    ⟨c, hc, hc3⟩
  have hDensity : DaggerMazur.PosLowerDensity (Predecessor c) :=
    STEP2_PREDECESSOR_DENSITY_AT_BAD_TARGET hPred hc hc3
  have hFloor := STEP5_BAD_TARGET_FORCES_POSITIVE_LAYER_FLOOR hc hDensity
  exact STEP6_FRONTIER_A_KILLS_POSITIVE_LAYER_FLOOR hFrontier hFloor

/-- Relative equivalence: once the fixed-target predecessor-density theorem is
available, Frontier A is exactly equivalent to ordinary Collatz. -/
theorem FRONTIER_A_IFF_COLLATZ_RELATIVE_TO_PREDECESSOR_DENSITY
    (hPred : ActualPredecessorDensity) : FrontierA ↔ Collatz := by
  constructor
  · intro hFrontier
    exact FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ hFrontier hPred
  · exact ACTUAL_FRONTIER_OF_COLLATZ

/-- Literature-bound corollary using the current Mazur declaration. -/
theorem FRONTIER_A_MAZUR_IMPLIES_COLLATZ
    (hFrontier : FrontierA) : Collatz := by
  exact FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
    hFrontier CollatzMazurLiterature.MAZUR_2026_PREDECESSOR_DENSITY

/-- Publication-facing equivalence under the current Mazur literature binding. -/
theorem FRONTIER_A_MAZUR_IFF_COLLATZ : FrontierA ↔ Collatz := by
  exact FRONTIER_A_IFF_COLLATZ_RELATIVE_TO_PREDECESSOR_DENSITY
    CollatzMazurLiterature.MAZUR_2026_PREDECESSOR_DENSITY

/-- A sound cofinally small layer-majorant certificate is sufficient to
supply Frontier A and hence Collatz under the current Mazur binding. -/
theorem FRONTIER_A_MAJORANT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ
    (C : FrontierMajorantCertificate) : Collatz := by
  apply FRONTIER_A_MAZUR_IMPLIES_COLLATZ
  exact FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_ACTUAL_FRONTIER C

end CollatzFrontierAProof
