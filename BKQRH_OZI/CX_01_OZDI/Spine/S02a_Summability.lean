import CX_01_OZDI.Spine.S02_DirichletGradient

noncomputable section
namespace CX01OZDI
open scoped BigOperators

-- Candidate proof: only static inspection, Mathlib API not checked.
theorem log_power_le_factorial_mul (x : ℝ) (m : ℕ) (hx : 1 ≤ x) :
    Real.log x ^ m ≤ (m.factorial : ℝ) * x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h := Real.pow_div_factorial_le_exp (Real.log x) hl m
  rw [Real.exp_log hx0] at h
  simpa only [mul_comm x (m.factorial : ℝ)] using (div_le_iff₀ hf).mp h

def coefficientMass (p : Poly) : ℝ :=
  ∑ i ∈ p.vars, ‖gradient p i‖ * (i.2.factorial : ℝ)

-- Isolate the finite-sum/cast implementation from the generic p-series step.
def QuadraticMajorantBridge : Prop :=
  ∀ (p : Poly) (n : ℕ),
    ‖coefficient p n‖ ≤ coefficientMass p / ((n : ℝ) + 1)^2

theorem summability_of_quadratic_majorant
    (h : QuadraticMajorantBridge)
    (hp : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2)) :
    SummabilityBridge := by
  intro p
  have hg := hp.mul_left (coefficientMass p)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hg
  intro n
  simpa [div_eq_mul_inv, mul_assoc] using h p n

end CX01OZDI

namespace CX01OZDI
open scoped BigOperators

-- R16: pointwise bound, with casts made explicit.
theorem gradient_term_majorant (c : ℂ) (x : ℝ) (k m : ℕ)
    (hx : 1 ≤ x) :
    ‖c * (((-Real.log x)^m : ℝ) : ℂ) / (x : ℂ)^(2*k+3)‖ ≤
      ‖c‖ * (m.factorial : ℝ) / x^2 := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have hpow : 1 ≤ x^(2*k) := one_le_pow₀ hx
  have hlog := log_power_le_factorial_mul x m hx
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0, abs_pow, abs_neg, abs_of_nonneg hl]
  rw [show 2*k+3 = 2*k+1+2 by omega, pow_add, pow_add, pow_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hfac : 0 ≤ (m.factorial : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlog (norm_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg c) (mul_nonneg hfac hx0.le))
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]

theorem quadratic_majorant_derived : QuadraticMajorantBridge := by
  intro p n
  classical
  unfold coefficient coefficientMass
  calc
    ‖∑ i ∈ p.vars, gradient p i *
      ((-Real.log ((n : ℝ) + 1)) ^ i.2 : ℝ) /
      (((n : ℂ) + 1) ^ (2 * i.1 + 3))‖ ≤
        ∑ i ∈ p.vars, ‖gradient p i *
          ((-Real.log ((n : ℝ) + 1)) ^ i.2 : ℝ) /
          (((n : ℂ) + 1) ^ (2 * i.1 + 3))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ p.vars, ‖gradient p i‖ * (i.2.factorial : ℝ) /
          ((n : ℝ) + 1)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa using gradient_term_majorant (gradient p i) ((n : ℝ)+1) i.1 i.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = _ := by rw [Finset.sum_div]

end CX01OZDI

namespace CX01OZDI
-- R17: use the standard real p-series and remove its initial term.
theorem shifted_quadratic_summable :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^ (2 : ℕ)) :=
    (Real.summable_one_div_nat_pow).2 (by decide : 1 < (2 : ℕ))
  have hs := (summable_nat_add_iff 1).2 h
  simpa [Nat.cast_add] using hs

theorem summability_derived : SummabilityBridge :=
  summability_of_quadratic_majorant quadratic_majorant_derived
    shifted_quadratic_summable
end CX01OZDI
