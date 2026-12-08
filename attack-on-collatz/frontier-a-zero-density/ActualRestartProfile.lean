import ActualRestartProfileMax

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace CollatzActualProfile

open CollatzBrutalChain CollatzFrontierBoundary

/-! ## Final closure signatures without arbitrary p or hActual -/

def ActualFrontier : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ layerMax N < ε

def ActualFiniteTail (C₀ ρ B : ℝ) : Prop :=
  ∀ M N : ℕ, 3 ≤ M → 1 ≤ N →
    absorbedMass N (K N - M) ≤ C₀ * ρ ^ M + B / DaggerMazur.H (N + 1)

theorem ACTUAL_PREDECESSOR_TO_GAP
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    MazurBadMassGap actualProfile :=
  CollatzHypothesisDischarge.MAZUR_GAP_FROM_ACTUAL_PREDECESSORS
    actualProfile ACTUAL_BAD_MASS_BINDING hPred

theorem ACTUAL_FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
    (C₀ ρ B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hFinite : ActualFiniteTail C₀ ρ B)
    (hFrontier : ActualFrontier)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Collatz := by
  exact CollatzHypothesisDischarge.FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
    actualProfile C₀ ρ B hρ0 hρ1 ACTUAL_BAD_MASS_BINDING hFinite hFrontier hPred

theorem ACTUAL_ASYMPTOTIC_FRONTIER_PREDECESSOR_CLOSURE
    (C₀ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hEnv : ∀ M : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        absorbedMass N (K N - M) ≤ C₀ * ρ ^ M + ε)
    (hFrontier : ActualFrontier)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Collatz := by
  exact CollatzHypothesisDischarge.ASYMPTOTIC_CLOSURE_WITH_SELECTOR_AND_GAP_DERIVED
    actualProfile C₀ ρ hρ0 hρ1 ACTUAL_BAD_MASS_BINDING hEnv hFrontier hPred

/-- The zero-profile converse is supplied without a density or tail input. -/
theorem ACTUAL_FRONTIER_OF_COLLATZ (hC : Collatz) : ActualFrontier := by
  have hBadZero : ∀ N : ℕ, CollatzHypothesisDischarge.actualBadMass N = 0 := by
    intro N
    calc
      CollatzHypothesisDischarge.actualBadMass N =
          DaggerMazur.density (fun _ => False) (N + 1) := by
        apply density_congr_on_prefix
        intro n hn
        apply iff_false_intro
        intro hBad
        exact hBad.2 (hC n hBad.1)
      _ = 0 := DaggerMazur.density_false _
  intro ε hε N₀
  refine ⟨N₀, le_refl _, ?_⟩
  have hBound := LAYER_MAX_LE_BAD N₀
  rw [hBadZero N₀] at hBound
  exact lt_of_le_of_lt hBound hε

/-- Conditional equivalence; it is not a proof of either side. -/
theorem ACTUAL_FRONTIER_IFF_COLLATZ
    (C₀ ρ B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hFinite : ActualFiniteTail C₀ ρ B)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    ActualFrontier ↔ Collatz := by
  constructor
  · intro hFrontier
    exact ACTUAL_FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
      C₀ ρ B hρ0 hρ1 hFinite hFrontier hPred
  · exact ACTUAL_FRONTIER_OF_COLLATZ

end CollatzActualProfile
