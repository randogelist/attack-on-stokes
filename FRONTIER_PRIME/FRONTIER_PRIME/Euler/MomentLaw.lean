import Mathlib

/-! Positive real exponential moments and their reflection about zero.
The excess density comes from the two elementary pole terms. -/

namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false

def MomentLaw (f : ℝ → ℂ) : Prop :=
  ∃ μ : Measure ℝ, SFinite μ ∧ ∀ x : ℝ, 2 ≤ x →
    Integrable (fun t : ℝ => Real.exp (x * t)) μ ∧
    ((∫ t : ℝ, Real.exp (x * t) ∂μ : ℝ) : ℂ) = f x

def ReflectMeasure (μ : Measure ℝ) (a : ℝ) : Prop :=
  μ {0} = 0 ∧
  (μ.map (fun t : ℝ => -t)).restrict (Set.Ioi 0) =
    (μ.restrict (Set.Ioi 0)).withDensity (fun t => ENNReal.ofReal (Real.exp t)) +
    (volume.restrict (Set.Ioi 0)).withDensity (fun t => ENNReal.ofReal (a * (Real.exp t - 1)))

end FrontierPrime.Expanded
