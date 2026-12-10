import MontgomeryTheoremPackage.Spine.Core

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Row sum of a finite centered shift family. -/
def finiteRowSum (a : α → β → ℝ) (n : α) : ℝ :=
  ∑ d : β, a n d

/-- Raw pair correlation sum in the base variable. -/
def finitePairSum (a : α → β → ℝ) (d₁ d₂ : β) : ℝ :=
  ∑ n : α, a n d₁ * a n d₂

/-- Raw four-point correlation sum in the base variable. -/
def finiteFourSum (a : α → β → ℝ) (d₁ d₂ d₃ d₄ : β) : ℝ :=
  ∑ n : α, a n d₁ * a n d₂ * a n d₃ * a n d₄

/--
Connected four-point numerator with all averaging denominators cleared.

If N=card α, this is N^2 times the usual connected four-point
correlation under the uniform probability measure on α.
-/
def finiteConnectedFourKernel
    (a : α → β → ℝ) (d₁ d₂ d₃ d₄ : β) : ℝ :=
  (Fintype.card α : ℝ) * finiteFourSum a d₁ d₂ d₃ d₄
    - finitePairSum a d₁ d₂ * finitePairSum a d₃ d₄
    - finitePairSum a d₁ d₃ * finitePairSum a d₂ d₄
    - finitePairSum a d₁ d₄ * finitePairSum a d₂ d₃

/-- Full signed four-shift connected aggregate. -/
def finiteConnectedFourAggregate (a : α → β → ℝ) : ℝ :=
  ∑ d₁ : β, ∑ d₂ : β, ∑ d₃ : β, ∑ d₄ : β,
    finiteConnectedFourKernel a d₁ d₂ d₃ d₄

/--
Denominator-cleared fourth cumulant numerator of the row sum.
-/
def finiteRowFourthCumulantNumerator (a : α → β → ℝ) : ℝ :=
  (Fintype.card α : ℝ) *
      (∑ n : α, (finiteRowSum a n) ^ 4)
    - 3 * (∑ n : α, (finiteRowSum a n) ^ 2) ^ 2

/-- Expand the square of a finite row sum. -/
theorem finiteRowSum_sq (a : α → β → ℝ) (n : α) :
    (finiteRowSum a n) ^ 2 =
      ∑ d₁ : β, ∑ d₂ : β, a n d₁ * a n d₂ := by
  unfold finiteRowSum
  rw [pow_two, Fintype.sum_mul_sum, ← Fintype.sum_prod_type]
  rfl

/-- Expand the fourth power of a finite row sum. -/
theorem finiteRowSum_fourth (a : α → β → ℝ) (n : α) :
    (finiteRowSum a n) ^ 4 =
      ∑ d₁ : β, ∑ d₂ : β, ∑ d₃ : β, ∑ d₄ : β,
        a n d₁ * a n d₂ * a n d₃ * a n d₄ := by
  rw [show (finiteRowSum a n) ^ 4 = ((finiteRowSum a n) ^ 2) ^ 2 by ring]
  rw [finiteRowSum_sq]
  rw [pow_two, Fintype.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  ring_nf
  rfl

/--
Exact finite cumulant identity.

The fourth cumulant of the sum over shifts is the sum of the connected
four-shift kernels.  This is the algebraic reason the WA07 prime donor must
preserve the signed aggregate instead of estimating each four-shift system
separately.
-/
theorem finiteConnectedFourAggregate_eq_cumulantNumerator
    (a : α → β → ℝ) :
    finiteConnectedFourAggregate a =
      finiteRowFourthCumulantNumerator a := by
  unfold finiteConnectedFourAggregate finiteConnectedFourKernel
    finiteRowFourthCumulantNumerator finiteFourSum finitePairSum
  rw [Fintype.sum_sub_distrib, Fintype.sum_sub_distrib,
    Fintype.sum_sub_distrib]
  simp_rw [Fintype.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [← Fintype.sum_prod_type]
  rw [← finiteRowSum_fourth]
  have hpair :
      (∑ d₁ : β, ∑ d₂ : β, ∑ n : α, a n d₁ * a n d₂)
        =
      ∑ n : α, (finiteRowSum a n) ^ 2 := by
    calc
      _ = ∑ n : α, ∑ d₁ : β, ∑ d₂ : β, a n d₁ * a n d₂ := by
        simp_rw [Fintype.sum_comm]
      _ = _ := by
        apply Fintype.sum_congr
        intro n
        symm
        exact finiteRowSum_sq a n
  -- The three pairings become the same scalar square after summing all shifts.
  simp_rw [Fintype.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [hpair]
  ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
