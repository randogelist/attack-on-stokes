import AttackOnTPC.RHTPC.Spine.Definitions

/-!
# Exact divisor split for the shifted prime mass

The cubic boundary belongs to the small divisors. The identity keeps
all prime powers detected by the von Mangoldt function.
-/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

private theorem divisor_split (X p : ℕ) :
    (∑ d ∈ smallDivisors X p, mob d * Real.log d) +
      (∑ d ∈ largeDivisors X p, mob d * Real.log d) =
        -ArithmeticFunction.vonMangoldt (p + 2) := by
  calc
    _ = ∑ d ∈ (p + 2).divisors, mob d * Real.log d := by
      have hlarge : largeDivisors X p =
          (p + 2).divisors.filter (fun d => ¬ d^3 ≤ X + 2) := by
        ext d
        simp only [largeDivisors, Finset.mem_filter, not_le]
      rw [hlarge]
      exact Finset.sum_filter_add_sum_filter_not (p + 2).divisors
        (fun d => d^3 ≤ X + 2) (fun d => mob d * Real.log d)
    _ = _ := by
      simpa only [mob, ArithmeticFunction.log_apply] using
        (ArithmeticFunction.sum_moebius_mul_log_eq (n := p + 2))

/-- The weighted mass is the small-divisor main term minus the large-divisor sum. -/
theorem mass_split (X : ℕ) : mass X = smallMain X - largeLog X := by
  unfold mass smallMain largeLog
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← neg_neg (ArithmeticFunction.vonMangoldt (p + 2)), ← divisor_split X p,
    mul_neg, mul_add]
  ring

end AttackOnTPC.RHTPC
