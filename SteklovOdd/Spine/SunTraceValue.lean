import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace SteklovOdd

open MeasureTheory

/-- Centered second moment on a boundary set of mass m. -/
noncomputable def sunTraceVariance (m : ℝ) (E : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in E, f x ^ 2) - (∫ x in E, f x)^2 / m

end SteklovOdd
