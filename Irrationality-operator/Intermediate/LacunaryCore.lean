import Intermediate.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Definitions for the concrete lacunary envelope providers.
This module introduces no axioms and depends on no intermediate edge. -/
namespace IrrationalityOperator.Intermediate

def lacunaryA (e : ℕ) (w : ℕ → ℕ) (j : ℕ) : ℕ := e * w j

def lacunaryB (b d c e j : ℕ) : ℕ := e * b^(d^j) + c

noncomputable def lacunaryU (b d c e n : ℕ) : ℝ :=
  ((e : ℝ) + (c : ℝ))^n *
    Real.exp ((((d : ℝ)^n - 1) / ((d : ℝ) - 1)) * Real.log (b : ℝ))

noncomputable def lacunaryV (b d n : ℕ) : ℝ :=
  2 * Real.exp (-(3/4 : ℝ) * (d : ℝ)^n * Real.log (b : ℝ))

end IrrationalityOperator.Intermediate
