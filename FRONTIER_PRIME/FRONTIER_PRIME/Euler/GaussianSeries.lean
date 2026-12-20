import FRONTIER_PRIME.Euler.LatticeBounds

/-! Gaussian summation on the image of the integer lattice. -/

namespace FrontierPrime.Expanded

open Filter
open scoped Topology

set_option autoImplicit false

private theorem gaussian_norm (t : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)‖ = Real.exp (-Real.pi * t ^ 2) := by
  rw [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem gaussian_translate_le {E : Type} [NormedAddCommGroup E]
    (x y : E) {B : ℝ} (hx : ‖x‖ ≤ B) :
    ‖Complex.exp (-(Real.pi : ℂ) * (‖x + y‖ : ℂ) ^ 2)‖ ≤
      Real.exp (Real.pi * B ^ 2) * Real.exp (-(Real.pi / 2) * ‖y‖ ^ 2) := by
  have h : ‖y‖ ≤ ‖x + y‖ + B := by
    simpa only [add_sub_cancel_left] using
      (norm_sub_le (x + y) x).trans (add_le_add le_rfl hx)
  have hs : ‖y‖ ^ 2 ≤ 2 * ‖x + y‖ ^ 2 + 2 * B ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg y) h 2).trans ?_
    nlinarith only [sq_nonneg (‖x + y‖ - B)]
  rw [gaussian_norm, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]

theorem gaussian_series {d : Type} [Fintype d]
    (A : (d → ℝ) ≃L[ℝ] EuclideanSpace ℝ d) :
    Summable (fun n : d → ℤ =>
      Complex.exp (-(Real.pi : ℂ) * (‖A (fun i => (n i : ℝ))‖ : ℂ) ^ 2)) ∧
    Continuous (fun x : d → ℝ => ∑' n : d → ℤ,
      Complex.exp (-(Real.pi : ℂ) * (‖A (x + fun i => (n i : ℝ))‖ : ℂ) ^ 2)) := by
  constructor
  · refine Summable.of_norm_bounded
      (summable_lattice_gaussian A (neg_lt_zero.mpr Real.pi_pos)) ?_
    intro n
    exact (gaussian_norm _).le
  · let f (n : d → ℤ) (x : d → ℝ) :=
      Complex.exp (-(Real.pi : ℂ) * (‖A (x + fun i => (n i : ℝ))‖ : ℂ) ^ 2)
    have hf (n : d → ℤ) : Continuous (f n) := by
      unfold f
      fun_prop
    have hs := summable_lattice_gaussian A
      (show -(Real.pi / 2) < 0 from neg_lt_zero.mpr (by positivity))
    rw [continuous_iff_continuousAt]
    intro x
    let B := ‖A x‖ + 1
    let s := {y : d → ℝ | ‖A y‖ < B}
    have ho : IsOpen s := isOpen_lt A.continuous.norm continuous_const
    have hx : s ∈ 𝓝 x := ho.mem_nhds (show ‖A x‖ < ‖A x‖ + 1 by linarith)
    have hcont : ContinuousOn (fun y => ∑' n, f n y) s := by
      refine continuousOn_tsum (f := f) (fun n => (hf n).continuousOn)
        (hs.mul_left (Real.exp (Real.pi * B ^ 2))) ?_
      intro n y hy
      unfold f
      rw [map_add]
      exact gaussian_translate_le _ _ (show ‖A y‖ < B from hy).le
    exact hcont.continuousAt hx

end FrontierPrime.Expanded
