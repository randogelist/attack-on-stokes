import Mathlib

/-!
The Royal Court weights, indexed from zero. The real Dirichlet series
gives the odd zeta values directly, without any analytic continuation.
-/

noncomputable section
namespace RoyalCourtChoice

set_option autoImplicit false

/-- The value ζ(2n + 3). The first term has denominator one. -/
def oddZeta (n : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (2 * n + 3)

theorem oddZeta_summable (n : ℕ) :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (2 * n + 3)) := by
  have h : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (2 * n + 3)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ (2 * n + 3)) 1).mpr h

theorem oddZeta_pos (n : ℕ) : 0 < oddZeta n := by
  unfold oddZeta
  have hp (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) ^ (2 * n + 3) := by positivity
  exact (oddZeta_summable n).tsum_pos (fun k => (hp k).le) 0 (hp 0)

theorem oddZeta_step (n : ℕ) : oddZeta (n + 1) ≤ oddZeta n := by
  unfold oddZeta
  refine Summable.tsum_le_tsum ?_ (oddZeta_summable (n + 1)) (oddZeta_summable n)
  intro k
  have hk : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hk (show 2 * n + 3 ≤ 2 * (n + 1) + 3 by omega))

/-- The paper's weight at digit j = n + 1. -/
def weight (n : ℕ) : ℝ :=
  oddZeta (n + 1) / ((2 : ℝ) ^ (3 ^ (n + 2) : ℕ) + 1)

theorem weight_pos (n : ℕ) : 0 < weight n :=
  div_pos (oddZeta_pos (n + 1)) (by positivity)

private theorem denom_step (n : ℕ) :
    10 * ((2 : ℝ) ^ (3 ^ (n + 2) : ℕ) + 1) ≤
      (2 : ℝ) ^ (3 ^ (n + 1 + 2) : ℕ) + 1 := by
  let x := (2 : ℝ) ^ (3 ^ (n + 2) : ℕ)
  have h₃ : (2 : ℕ) ≤ 3 ^ (n + 2) := by
    calc
      2 ≤ (3 : ℕ) ^ 1 := by norm_num
      _ ≤ 3 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx : 4 ≤ x := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ x := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h₃
  have hcub : (2 : ℝ) ^ (3 ^ (n + 1 + 2) : ℕ) = x ^ 3 := by
    rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ (3 : ℕ) (n + 2), pow_mul]
  rw [hcub]
  have hfactor : 10 ≤ x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 4)]
  calc
    10 * (x + 1) ≤ (x ^ 2 - x + 1) * (x + 1) :=
      mul_le_mul_of_nonneg_right hfactor (by linarith)
    _ = x ^ 3 + 1 := by ring

theorem weight_step (n : ℕ) : weight (n + 1) ≤ (1 / 10 : ℝ) * weight n := by
  unfold weight
  calc
    _ ≤ oddZeta (n + 1) / ((2 : ℝ) ^ (3 ^ (n + 1 + 2) : ℕ) + 1) :=
      div_le_div_of_nonneg_right (oddZeta_step (n + 1)) (by positivity)
    _ ≤ oddZeta (n + 1) / (10 * ((2 : ℝ) ^ (3 ^ (n + 2) : ℕ) + 1)) :=
      div_le_div_of_nonneg_left (oddZeta_pos (n + 1)).le (by positivity) (denom_step n)
    _ = _ := by rw [← div_div]; ring

end RoyalCourtChoice
end
