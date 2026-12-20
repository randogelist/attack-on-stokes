import FRONTIER_PRIME.AxisUnit.Defs

/-! Even moments determine a continuous function on the unit interval.
Approximate F after composing with the square root, then evaluate the
approximating polynomial at t². -/

set_option autoImplicit false

namespace FrontierPrime.AU
open MeasureTheory

private theorem test_integrable {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Icc 0 1))
    (p : Polynomial ℝ) :
    IntervalIntegrable (fun t : ℝ => p.eval (t ^ 2) * F t) volume 0 1 := by
  have hp : Continuous (fun t : ℝ => p.eval (t ^ 2)) :=
    p.continuous.comp (continuous_pow 2)
  exact (hp.continuousOn.mul hc).intervalIntegrable_of_Icc zero_le_one

private theorem polynomial_test {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Icc 0 1))
    (h : ∀ k : ℕ, moment k F = 0) (p : Polynomial ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1, p.eval (t ^ 2) * F t) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    rw [intervalIntegral.integral_add (test_integrable hc p) (test_integrable hc q),
      hp, hq, add_zero]
  | monomial k c =>
    have hk : (∫ t : ℝ in (0 : ℝ)..1, t ^ (2 * k) * F t) = 0 := h k
    simp only [Polynomial.eval_monomial, ← pow_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, hk, mul_zero]

theorem moments_unique {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Icc 0 1))
    (h : ∀ k : ℕ, moment k F = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = 0 := by
  intro t ht
  by_contra hne
  let A := ∫ x : ℝ in (0 : ℝ)..1, F x ^ 2
  have hc2 : ContinuousOn (fun x => F x ^ 2) (Set.Icc 0 1) := by
    simp only [pow_two]
    exact hc.mul hc
  have hA : 0 < A :=
    intervalIntegral.integral_pos zero_lt_one hc2 (fun _ _ => sq_nonneg _)
      ⟨t, ht, sq_pos_of_ne_zero hne⟩
  have hcomp : ContinuousOn (fun x => F (Real.sqrt x)) (Set.Icc (0 : ℝ) 1) :=
    hc.comp Real.continuous_sqrt.continuousOn
      (fun x hx => ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx.2⟩)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => F (Real.sqrt x)) hcomp (Real.sqrt (A / 2)) (Real.sqrt_pos.mpr (half_pos hA))
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      F x ^ 2 ≤ 2 * (p.eval (x ^ 2) * F x) + A / 2 := by
    have hx2 : x ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, by simpa only [one_pow] using pow_le_pow_left₀ hx.1 hx.2 2⟩
    have herr : |p.eval (x ^ 2) - F (Real.sqrt (x ^ 2))| < Real.sqrt (A / 2) :=
      hp (x ^ 2) hx2
    rw [Real.sqrt_sq hx.1, Real.lt_sqrt (abs_nonneg _), sq_abs] at herr
    nlinarith only [herr, sq_nonneg (p.eval (x ^ 2))]
  have hi := (test_integrable hc p).const_mul 2
  have hj : IntervalIntegrable (fun _ : ℝ => A / 2) volume 0 1 := intervalIntegrable_const
  have hle : A ≤ A / 2 := by
    calc
      A ≤ ∫ x : ℝ in (0 : ℝ)..1, 2 * (p.eval (x ^ 2) * F x) + A / 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          (hc2.intervalIntegrable_of_Icc zero_le_one) (hi.add hj) hpoint
      _ = A / 2 := by
        rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const_mul,
          polynomial_test hc h p, intervalIntegral.integral_const]
        simp
  exact (half_lt_self hA).not_ge hle

end FrontierPrime.AU
