import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A8 — Heat-resolvent Laplace identity

The support variable is real and lies in [0,1]. The scalar Laplace
kernel is stated against an explicit measure parameter. The volume
specialization and Fubini interchange are separate obligations.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace Secondgen.Foundations.A8

def heat {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (t : ℂ) : ℂ :=
  ∑ i ∈ s, weight i * Complex.exp (-t * (location i : ℂ))

def resolvent {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ s, weight i / (1 - z * (location i : ℂ))

def ScalarLaplaceKernelTarget (μ : Measure ℝ) (z : ℂ) (x : ℝ) : Prop :=
  0 ≤ x →
  x ≤ 1 →
  ‖z‖ < 1 →
    (∫ t : ℝ, Complex.exp (-(1 - z * (x : ℂ)) * (t : ℂ))
      ∂(μ.restrict (Set.Ioi (0 : ℝ)))) =
        (1 - z * (x : ℂ))⁻¹

def LaplaceMajorantTarget (z : ℂ) (x t : ℝ) : Prop :=
  0 ≤ x →
  x ≤ 1 →
  0 ≤ t →
  ‖z‖ < 1 →
    ‖Complex.exp (-(1 - z * (x : ℂ)) * (t : ℂ))‖
      ≤ Real.exp (-(1 - ‖z‖) * t)



/-- The intended Laplace identity uses Lebesgue measure on the positive ray. -/
def LebesgueLaplaceTarget (z : ℂ) (x : ℝ) : Prop :=
  ScalarLaplaceKernelTarget (volume : Measure ℝ) z x

theorem zeroMeasure_obstruction :
    ¬ ScalarLaplaceKernelTarget (0 : Measure ℝ) 0 0 := by
  intro h
  have heq := h le_rfl zero_le_one (by simp)
  simp at heq

theorem transfer_positive_ray (μ : Measure ℝ)
    (hμ : μ.restrict (Set.Ioi (0 : ℝ)) =
      (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
    (z : ℂ) (x : ℝ) (h : LebesgueLaplaceTarget z x) :
    ScalarLaplaceKernelTarget μ z x := by
  unfold ScalarLaplaceKernelTarget
  rw [hμ]
  exact h

end Secondgen.Foundations.A8
