import Mathlib
import CollatzDensity

/-!
Olivier Rozier, *The 3x+1 problem: a lower bound hypothesis*,
Hypothesis 2.3, equation (9), https://arxiv.org/html/1510.01610v4#S2.Thmtheorem3.

The project counts the odd inputs of the first j shortcut steps by
'CollatzAP.oddSteps j n'. The value at time j is excluded.
-/

namespace CollatzDeltaOne.Monks.RozierLBH

set_option autoImplicit false
noncomputable section

/-- Proportion of odd inputs, used only for positive lengths. -/
def ratio (n j : ℕ) : ℝ :=
  (CollatzAP.oddSteps j n : ℝ) / (j : ℝ)

/-- Mathlib uses natural logarithms. Rozier uses bits. -/
def entropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- A single instance of Rozier's inequality, with both powers real. -/
def Bound (C : ℝ) (n j : ℕ) : Prop :=
  (j : ℝ) ^ (-C) * (2 : ℝ) ^ ((j : ℝ) * (1 - entropyBits (ratio n j))) ≤ (n : ℝ)

/-- Uniform real constant, positive inputs, and exactly the (1,1) exception. -/
def CX_LIT_LBH : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n j : ℕ, 0 < n → 0 < j →
    (n, j) ≠ (1, 1) → Bound C n j

/-- Gap in natural logarithm units for any nondescending prefix. -/
def gap : ℝ := Real.log 2 - Real.binEntropy (4 / 7)

/-- The single conditional endpoint for this module. -/
def Statement : Prop := CX_LIT_LBH → CollatzDensity.OrdinaryCollatz

end
end CollatzDeltaOne.Monks.RozierLBH
