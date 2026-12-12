import BKQRH_OZI.Spine.VaughanBounds

/-! Support and pointwise bounds for the two factors in Vaughan's Type II term. -/

noncomputable section
namespace BKQ
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
set_option autoImplicit false

theorem arithTail_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f - arithCut U f) n = if n ≤ U then 0 else f n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  change f n + -(if n ≤ U then f n else 0) = _
  by_cases h : n ≤ U <;> simp [h]

theorem vaughanMoebius_zero (U n : ℕ) (hn : n ≤ U) :
    (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
        arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = 0 := by
  rw [coe_mul_zeta_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [arithTail_apply, if_pos ((Nat.divisor_le hd).trans hn)]

theorem vaughanMoebius_bound (U n : ℕ) :
    |(((ArithmeticFunction.moebius : ArithmeticFunction ℝ) -
        arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n| ≤ (n.divisors.card : ℝ) := by
  rw [coe_mul_zeta_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [arithTail_apply]
      split
      · norm_num
      · rw [ArithmeticFunction.intCoe_apply]
        rcases moebius_eq_or d with h | h | h <;> norm_num [h]
    _ = _ := by simp

theorem vaughanMangoldt_zero (V n : ℕ) (hn : n ≤ V) :
    (Λ - arithCut V Λ) n = 0 := by
  rw [arithTail_apply, if_pos hn]

theorem vaughanMangoldt_bound (V n : ℕ) :
    |(Λ - arithCut V Λ) n| ≤ Real.log n := by
  rw [arithTail_apply]
  split
  · rw [abs_zero]
    exact (vonMangoldt_nonneg (n := n)).trans vonMangoldt_le_log
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log

end BKQ
end
