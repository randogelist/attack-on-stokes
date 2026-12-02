import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace AHVR

/-- The point at height `τ` and signed horizontal distance `a` from the critical line. -/
noncomputable def chart (a τ : ℝ) : ℂ := ⟨1 / 2 + a, τ⟩

/-- The real part of the simple-pole response in these coordinates. -/
theorem chart_inverse_realPart (a τ t : ℝ) :
    ((chart a τ - chart 0 t)⁻¹).re = a / ((τ - t) ^ 2 + a ^ 2) := by
  have hre : (chart a τ - chart 0 t).re = a := by
    change (1 / 2 + a) - (1 / 2 + 0) = a
    ring
  have him : (chart a τ - chart 0 t).im = τ - t := rfl
  rw [Complex.inv_re, Complex.normSq_apply, hre, him]
  rw [show a * a + (τ - t) * (τ - t) = (τ - t) ^ 2 + a ^ 2 by ring]

end AHVR
