-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Tilt

/-! Unweighted exceptional sets, counted in complete binary periods. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

variable {t r n b c : ℕ} {A : Finset ℕ}

theorem unbalanced (hr : 2 ≤ r) (ht : n ≤ 2 * r * t) (hr4 : r ^ 4 ≤ n)
    (hn : 2 ^ 72 ≤ n) (hc : ¬ Balanced r t c) :
    (n : ℝ) ^ 8 * price r t ≤ tilt r ^ c + tilt r ^ t * (tilt r)⁻¹ ^ c := by
  have h : 0 < tilt r := by unfold tilt; positivity
  unfold Balanced at hc
  by_cases he : (r + 2) * t ≤ 2 * r * c
  · exact (upper_price (by omega) ht hr4 hn he).trans (le_add_of_nonneg_right (by positivity))
  have low : 2 * r * c < (r - 2) * t := by omega
  have hlo : (r - 2) * t ≤ r * t := Nat.mul_le_mul_right _ (by omega)
  have cv : c ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    rw [mul_assoc] at low
    omega
  have lt : (r + 2) * t ≤ 2 * r * (t - c) := by
    rw [Nat.sub_mul] at low
    rw [Nat.mul_sub, Nat.add_mul, mul_assoc 2 r t]
    omega
  rw [inv_pow, ← pow_sub₀ _ h.ne' cv]
  exact (upper_price (by omega) ht hr4 hn lt).trans (le_add_of_nonneg_left (by positivity))

theorem rare_count (hr : 2 ≤ r) (ht : n ≤ 2 * r * t) (hr4 : r ^ 4 ≤ n)
    (hn : 2 ^ 72 ≤ n) (hb : t ≤ b) (hA : A ⊆ range (2 ^ b))
    (hs : ∀ x ∈ A, ¬ Balanced r t (oddCount x t)) :
    (A.card : ℝ) * (n : ℝ) ^ 8 ≤ 2 * (2 : ℝ) ^ b := by
  let a := tilt r
  have ha : 0 < a := by unfold a tilt; positivity
  have hc : ∑ _x ∈ A, (n : ℝ) ^ 8 * price r t ≤
      ∑ x ∈ range (2 ^ b), (a ^ oddCount x t + a ^ t * a⁻¹ ^ oddCount x t) := by
    refine (sum_le_sum fun x hx => unbalanced hr ht hr4 hn (hs x hx)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hA
      (fun x _ _ => by change 0 ≤ a ^ _ + a ^ t * a⁻¹ ^ _; positivity)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, moment_range a hb,
    moment_range a⁻¹ hb, ← mul_assoc] at hc
  have hp : 0 < price r t := by unfold price; change 0 < ((1 + a) / 2) ^ t; positivity
  apply le_of_mul_le_mul_right _ hp
  refine hc.trans_eq ?_
  have he : a ^ t * (1 + a⁻¹) ^ t = (1 + a) ^ t := by
    rw [← mul_pow, mul_add, mul_one, mul_inv_cancel₀ ha.ne', add_comm]
  rw [price, div_pow, show tilt r = a from rfl,
    mul_left_comm (a ^ t) ((2 : ℝ) ^ (b - t)), he]
  conv_rhs => rw [show b = b - t + t by omega, pow_add]
  field_simp
  ring

end CollatzLocal.Power
end
