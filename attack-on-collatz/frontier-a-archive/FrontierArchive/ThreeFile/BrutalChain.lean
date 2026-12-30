import FrontierArchive.ThreeFile.Collatz

/-!
# Tao terminal window + Frontier max-layer + Mazur bad-mass rigidity

This file proves the abstract analytic closure chain used by the Collatz
project.  It introduces no research axiom.  Tao, Frontier A/B_max and Mazur
enter only through explicit propositions supplied as hypotheses.

The central layer split is

  bad(N) <= M * layerMax(N) + reverseMass(N,M).

`reverseMass N M` is intended to be the mass before the final `M` restart
layers (the project's `a_{K(N)-M}(N)`).
-/

namespace CollatzBrutalChain

/-- Public ordinary Collatz map, re-exported inside the historical namespace. -/
abbrev C := CollatzProblem.C

/-- Public finite iteration, re-exported inside the historical namespace. -/
abbrev iterate := CollatzProblem.iterate

/-- Public ordinary Collatz conjecture, re-exported inside the historical namespace. -/
abbrev Collatz : Prop := CollatzProblem.Collatz

/--
The minimal numerical profile needed by the closure argument.

* `bad N` is total bad harmonic mass at cutoff `N`;
* `layerMax N` is the largest restart-failure layer;
* `reverseMass N M` is the mass outside the last `M` layers.
-/
structure RestartMassProfile where
  bad : ℕ → ℝ
  layerMax : ℕ → ℝ
  reverseMass : ℕ → ℕ → ℝ
  layer_split :
    ∀ (N M : ℕ), 1 ≤ M →
      bad N ≤ (M : ℝ) * layerMax N + reverseMass N M

/--
Tao reduced to exactly the terminal-window statement needed downstream:
for every positive error budget, one fixed terminal window makes the
remaining reverse mass eventually smaller than that budget.
-/
def TaoTerminalTightness (p : RestartMassProfile) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, 1 ≤ M ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → p.reverseMass N M < ε

/--
The exact Frontier input needed by the closure.  For each fixed window
width `M`, the scaled largest layer can be made arbitrarily small at an
arbitrarily late cutoff.
-/
def FrontierScaledCofinalSmall (p : RestartMassProfile) : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    ∀ ε : ℝ, 0 < ε →
      ∀ N₀ : ℕ,
        ∃ N : ℕ, N₀ ≤ N ∧ (M : ℝ) * p.layerMax N < ε

/--
Mazur reduced to the only rigidity consequence needed here: if Collatz is
false, total bad mass has an eventual positive lower gap.
-/
def MazurBadMassGap (p : RestartMassProfile) : Prop :=
  ¬ Collatz →
    ∃ η : ℝ, 0 < η ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → η ≤ p.bad N

/--
The quantitative Tao extension in the form produced by the restart geometry.
No limit formalism is needed: at every fixed terminal-window width, the tail
is eventually bounded by `C₀ * ρ^M`.
-/
def ExponentialTerminalWindow
    (p : RestartMassProfile) (C₀ ρ : ℝ) : Prop :=
  ∀ M : ℕ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      p.reverseMass N M ≤ C₀ * ρ ^ M

/--
The only numerical property of an exponential bound used by the closure:
its envelope can be pushed below every positive budget at some positive
integer window width.  For `0 <= ρ < 1` this is the standard geometric
convergence fact.
-/
def GeometricWindowSelector (C₀ ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, 1 ≤ M ∧ C₀ * ρ ^ M < ε

/-- A selected exponential terminal window gives the corresponding tail budget. -/
theorem EXPONENTIAL_WINDOW_AT_SELECTED_M
    {p : RestartMassProfile} {C₀ ρ ε : ℝ} {M : ℕ}
    (hExp : ExponentialTerminalWindow p C₀ ρ)
    (hSel : C₀ * ρ ^ M < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → p.reverseMass N M < ε := by
  rcases hExp M with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro N hN
  exact lt_of_le_of_lt (hN₀ N hN) hSel

/-- Exponential decay plus the standard geometric selector implies Tao terminal tightness. -/
theorem EXPONENTIAL_WINDOW_IMPLIES_TERMINAL_TIGHTNESS
    {p : RestartMassProfile} {C₀ ρ : ℝ}
    (hExp : ExponentialTerminalWindow p C₀ ρ)
    (hSel : GeometricWindowSelector C₀ ρ) :
    TaoTerminalTightness p := by
  intro ε hε
  rcases hSel ε hε with ⟨M, hM, hCM⟩
  rcases EXPONENTIAL_WINDOW_AT_SELECTED_M hExp hCM with ⟨N₀, hTail⟩
  exact ⟨M, hM, N₀, hTail⟩

/--
If Mazur's lower gap is present and Tao has already made the reverse tail
smaller than half the gap, then a counterexample forces a quantitatively
heavy terminal layer window.
-/
theorem MAZUR_TAO_FORCE_HEAVY_WINDOW
    (p : RestartMassProfile)
    {η : ℝ} {N M : ℕ}
    (hM : 1 ≤ M)
    (hGap : η ≤ p.bad N)
    (hTail : p.reverseMass N M < η / 2) :
    η / 2 < (M : ℝ) * p.layerMax N := by
  have hSplit := p.layer_split N M hM
  linarith

/-- Eventual version of the heavy-terminal-window reduction. -/
theorem MAZUR_TAO_FORCE_EVENTUAL_HEAVY_WINDOW
    (p : RestartMassProfile)
    {η : ℝ} {M NGap NTail : ℕ}
    (hM : 1 ≤ M)
    (hGap : ∀ N : ℕ, NGap ≤ N → η ≤ p.bad N)
    (hTail : ∀ N : ℕ, NTail ≤ N → p.reverseMass N M < η / 2) :
    ∀ N : ℕ, max NGap NTail ≤ N →
      η / 2 < (M : ℝ) * p.layerMax N := by
  intro N hN
  have hNG : NGap ≤ N := le_trans (le_max_left _ _) hN
  have hNT : NTail ≤ N := le_trans (le_max_right _ _) hN
  exact MAZUR_TAO_FORCE_HEAVY_WINDOW p hM (hGap N hNG) (hTail N hNT)

/--
The brutally reduced contradiction: after a fixed Tao terminal window and
an eventual Mazur gap are chosen, ONE sufficiently late Frontier hit closes
the argument.
-/
theorem ONE_TERMINAL_WINDOW_CONTRADICTION
    (p : RestartMassProfile)
    {η : ℝ} {M N₀ : ℕ}
    (hη : 0 < η)
    (hM : 1 ≤ M)
    (hGap : ∀ N : ℕ, N₀ ≤ N → η ≤ p.bad N)
    (hTail : ∀ N : ℕ, N₀ ≤ N → p.reverseMass N M < η / 3)
    (hFrontierHit :
      ∃ N : ℕ, N₀ ≤ N ∧ (M : ℝ) * p.layerMax N < η / 3) :
    False := by
  rcases hFrontierHit with ⟨N, hN, hLayer⟩
  have hBad := hGap N hN
  have hRev := hTail N hN
  have hSplit := p.layer_split N M hM
  linarith

/--
Main abstract closure theorem:

  Tao terminal tightness
  + Frontier max-layer cofinal smallness
  + Mazur bad-mass rigidity
  => ordinary Collatz.
-/
theorem TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE
    (p : RestartMassProfile)
    (hTao : TaoTerminalTightness p)
    (hFrontier : FrontierScaledCofinalSmall p)
    (hMazur : MazurBadMassGap p) :
    Collatz := by
  by_contra hNotCollatz
  rcases hMazur hNotCollatz with ⟨η, hη, NGap, hGap⟩
  have hThird : 0 < η / 3 := by linarith
  rcases hTao (η / 3) hThird with ⟨M, hM, NTail, hTail⟩
  let N₀ := max NGap NTail
  rcases hFrontier M hM (η / 3) hThird N₀ with ⟨N, hN, hLayer⟩
  have hNG : NGap ≤ N := le_trans (le_max_left _ _) hN
  have hNT : NTail ≤ N := le_trans (le_max_right _ _) hN
  have hBad := hGap N hNG
  have hRev := hTail N hNT
  have hSplit := p.layer_split N M hM
  linarith

/--
Quantitative version using the exponential terminal-window theorem directly.
All `A, gamma` details have disappeared; only the resulting envelope and its
standard geometric selector remain.
-/
theorem EXPONENTIAL_TAO_FRONTIER_MAZUR_CLOSURE
    (p : RestartMassProfile)
    {C₀ ρ : ℝ}
    (hExp : ExponentialTerminalWindow p C₀ ρ)
    (hSelector : GeometricWindowSelector C₀ ρ)
    (hFrontier : FrontierScaledCofinalSmall p)
    (hMazur : MazurBadMassGap p) :
    Collatz := by
  apply TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE p
  · exact EXPONENTIAL_WINDOW_IMPLIES_TERMINAL_TIGHTNESS hExp hSelector
  · exact hFrontier
  · exact hMazur

/--
Logical reduction summary: the final proof never needs the full Tao profile,
all restart layers, or the full Mazur predecessor tree.  It consumes only
three reduced interfaces and the elementary layer split.
-/
theorem REDUCED_CHAIN_IS_SUFFICIENT
    (p : RestartMassProfile)
    (hTao : TaoTerminalTightness p)
    (hFrontier : FrontierScaledCofinalSmall p)
    (hMazur : MazurBadMassGap p) :
    Collatz :=
  TAO_TERMINAL_WINDOW_FRONTIER_MAZUR_CLOSURE p hTao hFrontier hMazur

end CollatzBrutalChain
