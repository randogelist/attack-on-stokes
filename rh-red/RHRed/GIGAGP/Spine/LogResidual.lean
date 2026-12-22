import RHRed.GIGAGP.Spine.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace GPArithmetic

noncomputable section

variable {b : ℕ} {κ : ℕ →₀ ℕ}

theorem deficit_mem_iff {p : ℕ} :
    p ∈ (b.factorization - κ).support ↔ κ p < b.factorization p := by
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply]
  omega

theorem prime_of_deficit_mem {p : ℕ} (hp : p ∈ (b.factorization - κ).support) :
    p.Prime := by
  have hlt : κ p < b.factorization p := deficit_mem_iff.mp hp
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_prime b h] at hlt
  exact Nat.not_lt_zero _ hlt

theorem log_residual_eq_sum (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p) :
    Real.log (residual b κ : ℝ) =
      ∑ p ∈ (b.factorization - κ).support,
        ((b.factorization p : ℝ) - (κ p : ℝ)) * Real.log (p : ℝ) := by
  have hnat : (∏ p ∈ (b.factorization - κ).support, p ^ ((b.factorization - κ) p)) =
      residual b κ := (residual_eq_prod hb hκ).symm
  have hreal : (∏ p ∈ (b.factorization - κ).support, (p : ℝ) ^ ((b.factorization - κ) p)) =
      (residual b κ : ℝ) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun m : ℕ => (m : ℝ)) hnat
  rw [← hreal, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    have hle : κ p ≤ b.factorization p := (deficit_mem_iff.mp hp).le
    rw [Real.log_pow, Finsupp.tsub_apply, Nat.cast_sub hle]
  · intro p hp
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast (prime_of_deficit_mem hp).ne_zero
    exact pow_ne_zero _ hn

end
end GPArithmetic
