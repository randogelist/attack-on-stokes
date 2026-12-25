import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Logarithmic coordinates in units of log 2, starting at log X. -/
noncomputable section
namespace FrontierWitness

def coord (X : ℝ) (r : ℕ) : ℝ := Real.log ((r : ℝ) / X) / Real.log 2

def InCells {d : ℕ} (ε : ℝ) (t : Fin d → ℝ) : Prop :=
  ∀ j, (j.val : ℝ) / (d : ℝ) < t j ∧ t j ≤ (j.val : ℝ) / (d : ℝ) + ε

end FrontierWitness
end
