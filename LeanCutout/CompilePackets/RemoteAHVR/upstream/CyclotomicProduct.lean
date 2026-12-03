import ClassCounts
import Mathlib.NumberTheory.AbelSummation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

noncomputable section

namespace NativeGRHCyclotomic

open Finset MeasureTheory
open GRHReorg.SignedLandau
open scoped BigOperators

/-- At indices at least two, the log of the cyclotomic evaluation is the
von Mangoldt weight. The evaluation is then nonzero, including at composites. -/
theorem eval_one_spec {n : ℕ} (hn : 2 ≤ n) :
    Polynomial.eval 1 (Polynomial.cyclotomic n ℝ) ≠ 0 ∧
    Real.log (Polynomial.eval 1 (Polynomial.cyclotomic n ℝ)) =
      ArithmeticFunction.vonMangoldt n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    cases k with
    | zero => omega
    | succ k =>
      letI : Fact p.Prime := ⟨hp⟩
      rw [Polynomial.eval_one_cyclotomic_prime_pow (p := p) k,
        ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact ⟨by exact_mod_cast hp.ne_zero, rfl⟩
  · have hpow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ n := by
      intro p hp k heq
      cases k with
      | zero => simp only [pow_zero] at heq; omega
      | succ k => exact h ((isPrimePow_nat_iff n).mpr ⟨p, k+1, hp, Nat.succ_pos _, heq⟩)
    rw [Polynomial.eval_one_cyclotomic_not_prime_pow hpow,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, Real.log_one]
    exact ⟨one_ne_zero, rfl⟩

private def factor (M N n : ℕ) : ℝ :=
  if 2 ≤ n ∧ n % M = 1 % M then
    (Polynomial.eval 1 (Polynomial.cyclotomic n ℝ)) ^ (N - n)
  else 1

/-- Product of the actual cyclotomic evaluations at one in the class of one,
with integral multiplicity N - n at each eligible index. -/
def product (M N : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc 0 N, factor M N n

private def coeff (M n : ℕ) : ℝ :=
  if n % M = 1 % M then ArithmeticFunction.vonMangoldt n else 0

private theorem factor_ne_zero (M N n : ℕ) : factor M N n ≠ 0 := by
  unfold factor
  split_ifs with h
  · exact pow_ne_zero _ (eval_one_spec h.1).1
  · exact one_ne_zero

private theorem log_factor (M N n : ℕ) (hle : n ≤ N) :
    Real.log (factor M N n) = ((N : ℝ) - n) * coeff M n := by
  by_cases hn : 2 ≤ n
  · by_cases hc : n % M = 1 % M
    · simp only [factor, if_pos (And.intro hn hc), Real.log_pow,
        Nat.cast_sub hle, (eval_one_spec hn).2, coeff, if_pos hc]
    · simp [factor, coeff, hc]
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
      simp [factor, coeff, ArithmeticFunction.vonMangoldt_apply_one]

private theorem sum_coeff (M : ℕ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coeff M n) = classPsi M x := by
  have hset : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 ⌊x⌋₊)]
  simp [coeff, classPsi]

/-- The log product at every natural cutoff, including zero, is the first
Riesz sum with the class-one von Mangoldt coefficients. -/
theorem log_product_eq_sum (M N : ℕ) :
    Real.log (product M N) =
      ∑ n ∈ Finset.Icc 0 N, ((N : ℝ) - n) *
        (if n % M = 1 % M then ArithmeticFunction.vonMangoldt n else 0) := by
  rw [product, Real.log_prod (fun n _ => factor_ne_zero M N n)]
  exact Finset.sum_congr rfl fun n hn => log_factor M N n (Finset.mem_Icc.mp hn).2

/-- Abel summation with the linear weight N - t identifies the logarithm
of the finite product with the unweighted integral of the class-one count. -/
theorem log_product_eq_integral (M N : ℕ) (hN : 1 ≤ N) :
    Real.log (product M N) =
      ∫ t in (1 : ℝ)..(N : ℝ), classPsi M t := by
  let f : ℝ → ℝ := fun t => (N : ℝ) - t
  have hd (t : ℝ) : HasDerivAt f (-1 : ℝ) t := by
    simpa [f] using (hasDerivAt_id' t).const_sub (N : ℝ)
  have hdf : deriv f = (fun _ : ℝ => -1) := funext fun t => (hd t).deriv
  have hi : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) (N : ℝ)) := by
    rw [hdf]
    exact continuous_const.integrableOn_Icc
  have hc : coeff M 0 = 0 := by simp [coeff]
  have habel := sum_mul_eq_sub_integral_mul₀' (coeff M) (f := f) hc N
    (fun t _ => (hd t).differentiableAt) hi
  rw [hdf] at habel
  calc
    _ = ∑ n ∈ Finset.Icc 0 N, ((N : ℝ) - n) * coeff M n := log_product_eq_sum M N
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
      simpa only [f, sub_self, zero_mul, zero_sub, neg_one_mul, sum_coeff,
        MeasureTheory.integral_neg, neg_neg] using habel

end NativeGRHCyclotomic
end

#print axioms NativeGRHCyclotomic.eval_one_spec
#print axioms NativeGRHCyclotomic.log_product_eq_sum
#print axioms NativeGRHCyclotomic.log_product_eq_integral
