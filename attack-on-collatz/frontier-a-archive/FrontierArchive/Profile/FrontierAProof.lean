import FrontierArchive.Profile.ZeroDensityClosure

set_option autoImplicit false

noncomputable section

namespace CollatzFrontierA

open CollatzBrutalChain
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin

/-- Frontier A: the maximal actual restart-failure layer is cofinally
arbitrarily small in normalized harmonic mass. -/
abbrev FrontierA : Prop := ActualFrontier

/-- Step 1. If ordinary Collatz fails, some bad orbit contains a positive
bad target not divisible by three, so Mazur's fixed-target theorem applies. -/
theorem STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
    (hNot : ¬ Collatz) :
    ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  exact BAD_HAS_ELIGIBLE_TARGET n hn

/-- Step 2. Frontier A forces zero lower normalized harmonic/logarithmic
mass for the full predecessor basin of every fixed bad target. -/
theorem STEP2_FRONTIER_FORCES_BAD_BASIN_LOWER_LOG_DENSITY_ZERO
    {c : ℕ} (hc : Bad c) (hFrontier : FrontierA) :
    CollatzZeroDensityATier.BasinLowerLogDensityZero c := by
  exact CollatzZeroDensityATier.ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO
    hc hFrontier

/-- Step 3. Positive lower natural density of the same predecessor basin
forces an eventual positive normalized harmonic/logarithmic mass. -/
theorem STEP3_PREDECESSOR_DENSITY_FORCES_POSITIVE_LOG_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N := by
  exact BASIN_POSITIVE_HARMONIC_GAP hDensity

/-- Step 4. The zero-liminf conclusion from Frontier A and the eventual
positive lower bound from predecessor density are incompatible. -/
theorem STEP4_FRONTIER_VS_PREDECESSOR_DENSITY_CONTRADICTION
    {c : ℕ} (hc : Bad c) (hFrontier : FrontierA)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) : False := by
  have hZero :=
    STEP2_FRONTIER_FORCES_BAD_BASIN_LOWER_LOG_DENSITY_ZERO hc hFrontier
  rcases STEP3_PREDECESSOR_DENSITY_FORCES_POSITIVE_LOG_MASS hDensity with
    ⟨η, hη, N₀, hPositive⟩
  rcases hZero η hη N₀ with ⟨N, hN, hSmall⟩
  exact (not_lt_of_ge (hPositive N hN)) hSmall

/-- Step 5. Frontier A plus the fixed-target predecessor-density theorem
proves ordinary Collatz. This theorem keeps the literature input explicit. -/
theorem FRONTIER_A_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
    (hFrontier : FrontierA)
    (hPred : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNot
  rcases STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET hNot with
    ⟨c, hc, hc3⟩
  exact STEP4_FRONTIER_VS_PREDECESSOR_DENSITY_CONTRADICTION
    hc hFrontier (hPred c hc.1 hc3)

/-- Step 6. Conversely, if Collatz holds there are no actual failure layers,
so Frontier A holds trivially. No density theorem is used in this direction. -/
theorem COLLATZ_IMPLIES_FRONTIER_A (hC : Collatz) : FrontierA := by
  exact ACTUAL_FRONTIER_OF_COLLATZ hC

/-- Semantic Frontier-A equivalence, with the sole external mathematical
input displayed as an ordinary theorem parameter. -/
theorem FRONTIER_A_IFF_COLLATZ
    (hPred : ActualPredecessorDensity) : FrontierA ↔ Collatz := by
  constructor
  · intro hFrontier
    exact FRONTIER_A_PREDECESSOR_DENSITY_IMPLIES_COLLATZ hFrontier hPred
  · exact COLLATZ_IMPLIES_FRONTIER_A

/-- Publication-facing forward theorem after binding Mazur's fixed-target
predecessor-density theorem. -/
theorem MAZUR_FRONTIER_A_IMPLIES_COLLATZ
    (hFrontier : FrontierA) : Collatz := by
  exact FRONTIER_A_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
    hFrontier CollatzMazurLiterature.MAZUR_2026_PREDECESSOR_DENSITY

/-- Publication-facing Frontier-A equivalence after binding Mazur. -/
theorem MAZUR_FRONTIER_A_IFF_COLLATZ : FrontierA ↔ Collatz := by
  exact FRONTIER_A_IFF_COLLATZ
    CollatzMazurLiterature.MAZUR_2026_PREDECESSOR_DENSITY

end CollatzFrontierA
