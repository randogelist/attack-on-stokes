import GL2EligibleCriterion.Spine.Remainder
import GL2EligibleCriterion.Spine.Landau

/-!
BX09. Subtract an arbitrary finite family of place-power terms before
applying positivity. This bounds all finite sums of norms, including
families that contain only part of a fiber of places of equal norm.
-/
set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward

open GL2Improvement
open scoped ComplexOrder

/-- On a diagonal the norm at z is the real part at the real abscissa.
No grouping or infinite summation is involved in this identity. -/
private theorem diagonal_term_norm {V : Type*} (R : Places V) (f : V × ℕ → ℝ)
    (z : ℂ) (i : V × ℕ) :
    ‖term R f f z i‖ = (term R f f (z.re : ℂ) i).re := by
  let b := R.weight i * (f i * f i)
  let y := Real.log ((R.q i.1 : ℝ) ^ (i.2 + 1))
  have hb : 0 ≤ b := mul_nonneg (R.weight_nonneg i) (mul_self_nonneg _)
  have he : Complex.exp (-(z.re : ℂ) * (y : ℂ)) = (Real.exp (-z.re * y) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  change ‖(b : ℂ) * Complex.exp (-z * (y : ℂ))‖ =
    ((b : ℂ) * Complex.exp (-(z.re : ℂ) * (y : ℂ))).re
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hb, Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Analytic continuation of a far-right majorant gives absolute
convergence of the diagonal place-power sum throughout Re z > 1. -/
theorem diagonal_sum {V : Type*} {R : Places V} {f : V × ℕ → ℝ} {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ F {z : ℂ | 1 < z.re}) (M : Majorant R f F)
    (z : ℂ) (hz : 1 < z.re) : Summable (term R f f z) := by
  apply Summable.of_norm
  refine summable_of_sum_le (c := (F (z.re : ℂ)).re) (fun i => norm_nonneg _) ?_
  intro s
  have ha' : AnalyticOnNhd ℂ (fun w => F w - ∑ i ∈ s, term R f f w i)
      {w : ℂ | 1 < w.re} := by
    intro w hw
    have hs : AnalyticAt ℂ (fun u => ∑ i ∈ s, term R f f u i) w := by
      unfold term
      fun_prop
    exact (ha w hw).sub hs
  obtain ⟨a, c, hp, hb, he⟩ := M.remainder s
  have hn := nonneg_halfplane ha' hp hb he hz
  change 0 ≤ F (z.re : ℂ) - ∑ i ∈ s, term R f f (z.re : ℂ) i at hn
  have hr := (Complex.nonneg_iff.mp hn).1
  rw [Complex.sub_re, Complex.re_sum] at hr
  simpa only [diagonal_term_norm] using sub_nonneg.mp hr

end GL2RankinSelbergProducts.Forward
end
