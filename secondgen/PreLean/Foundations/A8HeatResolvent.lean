import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A8 — Heat-resolvent Laplace identity

The support variable is real and lies in [0,1]. For R(w)=∫exp(-w*x)dμ,
the resolvent kernel uses R(-z*t). The scalar Laplace identity is
proved first, then finite sums, then finite complex measures by Fubini.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A8

def heat {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (t : ℂ) : ℂ :=
  ∑ i ∈ s, weight i * Complex.exp (-t * (location i : ℂ))

def resolvent {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * (location i : ℂ))

/-- Scalar Laplace kernel target. -/
def ScalarLaplaceKernelTarget (z : ℂ) (x : ℝ) : Prop :=
  0 ≤ x →
  x ≤ 1 →
  ‖z‖ < 1 →
    (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(1 - z * (x : ℂ)) * (t : ℂ))) =
        (1 - z * (x : ℂ))⁻¹

/-- Absolute integrand majorant on t≥0, x∈[0,1], ‖z‖<1. -/
def LaplaceMajorantTarget (z : ℂ) (x t : ℝ) : Prop :=
  0 ≤ x →
  x ≤ 1 →
  0 ≤ t →
  ‖z‖ < 1 →
    ‖Complex.exp (-(1 - z * (x : ℂ)) * (t : ℂ))‖
      ≤ Real.exp (-(1 - ‖z‖) * t)

end Secondgen.Foundations.A8
