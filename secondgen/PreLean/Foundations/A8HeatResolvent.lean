import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A8 — Heat-resolvent Laplace identity

The support variable is real and lies in [0,1]. The scalar Laplace
kernel is stated against an explicit measure parameter. We prove the volume
specialization and the finite heat identity. Countable interchange is separate.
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

private theorem exponent_re_bound (z : ℂ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (-(1 - z * (x : ℂ))).re ≤ -(1 - ‖z‖) := by
  rw [Complex.neg_re, Complex.sub_re, Complex.one_re]
  apply neg_le_neg
  apply sub_le_sub_left
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  exact mul_le_of_le_one_right (norm_nonneg _) hx1

theorem laplace_majorant (z : ℂ) (x t : ℝ) : LaplaceMajorantTarget z x t := by
  intro hx hx1 ht _
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (exponent_re_bound z hx hx1) ht)

theorem lebesgue_laplace (z : ℂ) (x : ℝ) : LebesgueLaplaceTarget z x := by
  intro hx hx1 hz
  have ha : (-(1 - z * (x : ℂ))).re < 0 :=
    (exponent_re_bound z hx hx1).trans_lt (neg_neg_of_pos (sub_pos.mpr hz))
  rw [integral_exp_mul_complex_Ioi ha]
  simp [div_eq_mul_inv]

/-- Finite atomic Laplace representation. Only the atoms in s need support bounds. -/
theorem finite_heat_resolvent {ι : Type*} (s : Finset ι)
    (weight : ι → ℂ) (location : ι → ℝ) (z : ℂ) (hz : ‖z‖ < 1)
    (hs : ∀ i ∈ s, location i ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ)) * heat s weight location (-z * (t : ℂ))) =
      resolvent s weight location z := by
  let f : ι → ℝ → ℂ := fun i t =>
    weight i * Complex.exp (-(1 - z * (location i : ℂ)) * (t : ℂ))
  have hf : ∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i hi
    have ha : (-(1 - z * (location i : ℂ))).re < 0 :=
      (exponent_re_bound z (hs i hi).1 (hs i hi).2).trans_lt
        (neg_neg_of_pos (sub_pos.mpr hz))
    exact Integrable.const_mul (integrableOn_exp_mul_complex_Ioi ha 0) (weight i)
  have he (t : ℝ) : Complex.exp (-(t : ℂ)) *
      heat s weight location (-z * (t : ℂ)) = ∑ i ∈ s, f i t := by
    unfold heat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [f]
    rw [mul_left_comm, ← Complex.exp_add]
    exact congrArg (fun u : ℂ => weight i * Complex.exp u) (by ring)
  simp_rw [he]
  rw [integral_finsetSum s hf]
  unfold resolvent
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := lebesgue_laplace z (location i) (hs i hi).1 (hs i hi).2 hz
  dsimp only [f]
  rw [integral_const_mul, h, div_eq_mul_inv]

end Secondgen.Foundations.A8
