import BKQRH_OZI.Spine.VaughanBounds

/-!
# Coefficient bounds for the Type I terms in Vaughan's formula

The truncated convolution is supported on indices at most U V.
Taking absolute values leaves at most the full divisor sum of Λ.
-/

noncomputable section
namespace BKQ
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
set_option autoImplicit false

private theorem arithCut_above (U n : ℕ) (f : ArithmeticFunction ℝ) (hn : U < n) :
    (arithCut U f) n = 0 := by
  change (if n ≤ U then f n else 0) = 0
  exact if_neg hn.not_ge

theorem cutMoebius_bound (U n : ℕ) :
    |(arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) n| ≤ 1 := by
  change |if n ≤ U then (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n else 0| ≤ 1
  split
  · rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  · simp

theorem cutMoebius_zero (U n : ℕ) (hn : U < n) :
    (arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) n = 0 :=
  arithCut_above U n _ hn

private theorem cutMangoldt_bound (V n : ℕ) : |(arithCut V Λ) n| ≤ Λ n := by
  change |if n ≤ V then Λ n else 0| ≤ Λ n
  split
  · exact (abs_of_nonneg vonMangoldt_nonneg).le
  · rw [abs_zero]
    exact vonMangoldt_nonneg

theorem cutConvolution_bound (U V n : ℕ) :
    |(arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * arithCut V Λ) n| ≤
      Real.log n := by
  rw [mul_comm, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => (arithCut V Λ) i *
      (arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) j),
    ← vonMangoldt_sum, ← Real.norm_eq_abs]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul (cutMangoldt_bound V i) (cutMoebius_bound U (n / i))
    (abs_nonneg _) vonMangoldt_nonneg).trans_eq (mul_one _)

theorem cutConvolution_zero (U V n : ℕ) (hn : U * V < n) :
    (arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * arithCut V Λ) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hu : p.1 ≤ U
  · have hv : V < p.2 := by
      by_contra! h
      exact hn.not_ge (he.symm.le.trans (Nat.mul_le_mul hu h))
    rw [arithCut_above V p.2 Λ hv, mul_zero]
  · rw [cutMoebius_zero U p.1 (lt_of_not_ge hu), zero_mul]

end BKQ
end
