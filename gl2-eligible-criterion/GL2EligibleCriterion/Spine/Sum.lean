import GL2FixedGap.main

/-! Absolute convergence of the signed prime-power sums follows from the
two square sums. A single real abscissa supplies a uniform majorant on
the half-plane to its right, before any grouping by the norm. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward
open GL2Improvement

def term {V : Type*} (R : Places V) (f g : V × ℕ → ℝ) (s : ℂ) (i : V × ℕ) : ℂ :=
  ((R.weight i * (f i * g i) : ℝ) : ℂ) *
    Complex.exp (-s * (Real.log ((R.q i.1 : ℝ) ^ (i.2 + 1)) : ℂ))

variable {V : Type*} {R : Places V} {f g : V × ℕ → ℝ}

private theorem term_norm (R : Places V) (f g : V × ℕ → ℝ) (s : ℂ) (i : V × ℕ) :
    ‖term R f g s i‖ = |R.weight i| * (|f i| * |g i|) *
      Real.exp (-s.re * Real.log ((R.q i.1 : ℝ) ^ (i.2 + 1))) := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, mul_zero, sub_zero]

theorem signed_sum {s : ℂ} (hf : Summable (term R f f s)) (hg : Summable (term R g g s)) :
    Summable (term R f g s) := by
  refine Summable.of_norm_bounded
    ((summable_norm_iff.mpr hf).add (summable_norm_iff.mpr hg)) ?_
  intro i
  change ‖term R f g s i‖ ≤ ‖term R f f s i‖ + ‖term R g g s i‖
  rw [term_norm, term_norm, term_norm, ← add_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (Real.exp_pos _).le
  linarith only [sq_nonneg (|f i| - |g i|), mul_nonneg (abs_nonneg (f i)) (abs_nonneg (g i))]

private theorem norm_le_at_real (R : Places V) (f g : V × ℕ → ℝ) (i : V × ℕ)
    {σ : ℝ} {w : ℂ} (hw : σ < w.re) :
    ‖term R f g w i‖ ≤ ‖term R f g (σ : ℂ) i‖ := by
  have hl : 0 ≤ Real.log ((R.q i.1 : ℝ) ^ (i.2 + 1)) := by
    rw [Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg _) (R.weight_nonneg i)
  rw [term_norm, term_norm, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) hl)) (by positivity)

theorem sum_analytic (h : ∀ s : ℂ, 1 < s.re → Summable (term R f g s)) :
    AnalyticOnNhd ℂ (fun s => ∑' i, term R f g s i) {s : ℂ | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  obtain ⟨σ, hσ, hσs⟩ := exists_between hs
  have ho : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hu : Summable (fun i => ‖term R f g (σ : ℂ) i‖) :=
    summable_norm_iff.mpr (h (σ : ℂ) (by simpa only [Complex.ofReal_re] using hσ))
  have hd : DifferentiableOn ℂ (fun w => ∑' i, term R f g w i) {w : ℂ | σ < w.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun i w => term R f g w i) hu ?_ ho ?_
    · intro i
      unfold term
      fun_prop
    · intro i w hw
      exact norm_le_at_real R f g i (σ := σ) (w := w) hw
  exact hd.analyticOnNhd ho s hσs

end GL2RankinSelbergProducts.Forward
end
