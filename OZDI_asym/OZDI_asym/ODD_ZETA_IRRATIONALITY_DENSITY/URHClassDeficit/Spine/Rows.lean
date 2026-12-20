import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.main

/-!
# Relative field coefficients, §97.1

Cancel the common pole in the complex series. Taking a real part or
a negative part prior to subtraction would change the problem.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ClassDeficit

open SelectedRealization Infrastructure WX03.Descent

theorem cumulative_sub (a b : ℕ → ℂ) :
    cumulative (a - b) = cumulative a - cumulative b := by
  funext n
  simp only [cumulative, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0 <;> simp [hk]

variable (H T : Type) [Field H] [NumberField H] [Field T] [NumberField T]

theorem relative_error :
    cumulative (LSeries.logMul (fieldRow H - fieldRow T)) =
      fieldError H - fieldError T := by
  unfold fieldError
  rw [← cumulative_sub]
  congr 1
  funext n
  simp only [LSeries.logMul, Pi.sub_apply, mul_sub]
  ring

def weight (n : ℕ) : ℝ :=
  (LSeries.logMul (fieldRow H - fieldRow T) n).re

theorem weight_zero : weight H T 0 = 0 := by
  simp [weight, LSeries.logMul, row_support H not_isPrimePow_zero,
    row_support T not_isPrimePow_zero]

theorem weight_prime (p : Nat.Primes) :
    weight H T p.val =
      Real.log (p.val : ℝ) * ((primeCount H p : ℝ) - (primeCount T p : ℝ)) := by
  have hp : (0 : ℝ) ≤ p.val := by positivity
  unfold weight LSeries.logMul
  rw [Pi.sub_apply, row_prime H p, row_prime T p]
  suffices Complex.log (p.val : ℂ) *
      ((primeCount H p : ℂ) - (primeCount T p : ℂ)) =
      ((Real.log (p.val : ℝ) * ((primeCount H p : ℝ) - (primeCount T p : ℝ)) : ℝ) : ℂ) by
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  simp only [Complex.ofReal_mul, Complex.ofReal_log hp, Complex.ofReal_sub,
    Complex.ofReal_natCast]

/-- The non-prime entries of the full row are removed only here. -/
def primeWeight (n : ℕ) : ℝ := if n.Prime then weight H T n else 0

def powerCost (n : ℕ) : ℝ := if n.Prime then 0 else |weight H T n|

theorem powerCost_nonneg (n : ℕ) : 0 ≤ powerCost H T n := by
  unfold powerCost
  split <;> positivity

theorem powerCost_zero : powerCost H T 0 = 0 := by
  simp [powerCost, weight_zero]

#print axioms relative_error
#print axioms weight_prime

end Secondgen.Admission.OddURH.ClassDeficit

end
