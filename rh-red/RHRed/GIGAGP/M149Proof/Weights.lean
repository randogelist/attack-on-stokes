import RHRed.GIGAGP.M149Proof.ForwardExtra
import Mathlib.Data.Nat.Log

/-!
The finite check needs only integer weights for eighth powers. For a prime
p the bitlength of p^8 brackets 8 log₂ p to within one. This uses no real
arithmetic and does not construct either of the two products.
-/
set_option autoImplicit false
namespace GPArithmetic.M149
open Finset

def weight (q t extra : ℕ) : ℕ :=
  ∑ j ∈ (Icc 1 t).filter (fun j => Nat.Prime (q * j + 1)),
    (Nat.log 2 ((q * j + 1) ^ 8) + extra) * (t - j)

theorem weight_lower (q t : ℕ) : 2 ^ weight q t 0 ≤ U q t ^ 8 := by
  rw [weight, U, ← prod_pow_eq_pow_sum, ← prod_pow]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j _
  simp only [Nat.add_zero, pow_mul]
  rw [← pow_mul (q*j+1) (t-j), Nat.mul_comm (t-j) 8, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by positivity)) _

theorem weight_upper (q t : ℕ) : U q t ^ 8 ≤ 2 ^ weight q t 1 := by
  rw [weight, U, ← prod_pow_eq_pow_sum, ← prod_pow]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j _
  rw [pow_mul 2, ← pow_mul (q*j+1) (t-j), Nat.mul_comm (t-j) 8, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _

theorem comparison_of_weights (q n : ℕ)
    (h : weight q (2*n^2) 1 ≤ 4 * weight q (n*(n+q)) 0) : A q n ≤ B q n := by
  have cmp : A q n ^ 8 ≤ B q n ^ 8 := by
    unfold A B
    refine (weight_upper q _).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans ?_)
    rw [Nat.mul_comm 4, pow_mul, ← pow_mul _ 4 8, Nat.mul_comm 4 8, pow_mul]
    exact Nat.pow_le_pow_left (weight_lower q _) _
  exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_left hlt (by decide : 8 ≠ 0)).not_ge cmp

def FiniteWeights : Prop :=
  ∀ q n : ℕ, 2 ≤ q → q < n → q < 100 → n < 256 →
    weight q (2*n^2) 1 ≤ 4 * weight q (n*(n+q)) 0

theorem finiteComparisons_of_weights (h : FiniteWeights) : FiniteComparisons :=
  fun q n hq hn hq' hn' => comparison_of_weights q n (h q n hq hn hq' hn')

#print axioms finiteComparisons_of_weights
end GPArithmetic.M149
