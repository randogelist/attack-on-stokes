import FRONTIER_PRIME.Euler.ZeroCounts
import FRONTIER_PRIME.Euler.DyadicSummability
import FRONTIER_PRIME.Euler.Pointwise
import FRONTIER_PRIME.Euler.Affine
import Mathlib.Analysis.Complex.JensenFormula

/-! A dyadic maximum bound of order R log R suffices for inverse-square
summability of the entire divisor, counted with analytic multiplicity. -/
namespace FrontierPrime.Expanded
open NumberField TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

def DyadicGrowth (Q : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) ((2 : ℝ)^(n+2)),
    ‖Q z‖ ≤ Real.exp (A * ((n : ℝ)+1) * (2 : ℝ)^n)

theorem inv_sq_from_growth {Q : ℂ → ℂ} (hd : Differentiable ℂ Q) (h0 : Q 0 ≠ 0)
    (hg : DyadicGrowth Q) :
    Summable (fun i : EntireZeroIndex Q => (‖i.1.val‖⁻¹)^2) := by
  obtain ⟨A,ha,hA⟩ := hg
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine inv_sq_from_counts (fun i : EntireZeroIndex Q => i.1.val) (small_finite hd h0)
    ((A + |Real.log ‖Q 0‖|) / Real.log 2) (by positivity) ?_
  intro n S hS
  let r : ℝ := 2^(n+1)
  let R : ℝ := 2^(n+2)
  let M := Real.exp (A * ((n : ℝ) + 1) * (2 : ℝ)^n)
  have hr : 0 < r := by unfold r; positivity
  have hR : R = r * 2 := by unfold R r; rw [pow_succ (2 : ℝ) (n+1)]
  have hrR : |r| < |R| := by
    rw [abs_of_pos hr, hR, abs_of_pos (by positivity)]
    linarith
  have hm : 1 ≤ M := Real.one_le_exp_iff.mpr (by positivity)
  have hf : AnalyticOnNhd ℂ Q (Metric.closedBall 0 |R|) := fun z _ => hd.analyticAt z
  have hb : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, ‖Q z‖ ≤ M := by
    rw [abs_of_pos (show 0 < R by unfold R; positivity)]
    exact hA n
  have hu := AnalyticOnNhd.sum_divisor_le (abs_pos.mpr hr.ne') hrR hm hf h0 hb
  have hdv := count_le_divisor hd h0 hr S hS
  rw [abs_of_pos hr, show R / r = 2 by rw [hR, mul_div_cancel_left₀ _ hr.ne']] at hu
  refine le_trans (b := Real.log (M / ‖Q 0‖) / Real.log 2) ?_ ?_
  · refine le_trans ?_ hu
    exact_mod_cast hdv
  have hscale : 1 ≤ ((n : ℝ) + 1) * (2 : ℝ)^n :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))
  rw [Real.log_div (by unfold M; positivity) (norm_ne_zero_iff.mpr h0)]
  unfold M
  rw [Real.log_exp, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hl.le
  have hbnd := mul_le_mul_of_nonneg_left hscale (abs_nonneg (Real.log ‖Q 0‖))
  linarith only [hbnd, neg_le_abs (Real.log ‖Q 0‖)]

theorem E09_of_growth_and_factorization {m n : ℕ}
    (F : DedekindContinuation (KField m n)) {Q : ℂ → ℂ}
    (hd : Differentiable ℂ Q)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z =
      completed (rCount m n) (cCount m n) (logDiscK m n) F.value z)
    (hs : ∀ z, Q (1 - z) = Q z)
    (hg : DyadicGrowth Q)
    (hf : ∃ A B : ℂ, ∀ z : ℂ, Q z = exponential A B z *
      ∏' i : EntireZeroIndex Q, genusFactor i.1.val z) : E09_HadamardProduct F := by
  have h0 : Q 0 ≠ 0 := by
    intro h
    have hh := ((completion_zero_iff F hd.continuous.continuousAt hc hs 0).mp h).1.1
    rw [Complex.zero_re] at hh
    exact lt_irrefl _ hh
  exact E09_of_pointwise F hd hc hs (inv_sq_from_growth hd h0 hg) hf

/-- It is enough to construct the symmetric completion and a holomorphic
logarithm of its quotient by the genus-one product with a one-sided bound. -/
theorem E09_of_quotient {m n : ℕ}
    (F : DedekindContinuation (KField m n)) {Q : ℂ → ℂ}
    (hd : Differentiable ℂ Q)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z =
      completed (rCount m n) (cCount m n) (logDiscK m n) F.value z)
    (hs : ∀ z, Q (1 - z) = Q z)
    (hg : DyadicGrowth Q)
    (hq : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ SubquadraticRealPart g ∧
      ∀ z : ℂ, Q z = Complex.exp (g z) *
        ∏' i : EntireZeroIndex Q, genusFactor i.1.val z) : E09_HadamardProduct F := by
  obtain ⟨g,hdg,hb,he⟩ := hq
  refine E09_of_growth_and_factorization F hd hc hs hg ⟨g 0, deriv g 0, ?_⟩
  intro z
  rw [he z, affine_of_subquadratic hdg hb z]
  <;> rfl

end FrontierPrime.Expanded
