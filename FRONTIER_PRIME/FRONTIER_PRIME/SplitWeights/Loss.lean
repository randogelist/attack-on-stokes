import FRONTIER_PRIME.Spine.Kummer

/-! A power bound to absorb a per-modulus error of order X^(3/5) n.
All exponents in the inequalities below are natural numbers. -/
noncomputable section
namespace FrontierPrime.SW
set_option autoImplicit false

def loss : ℝ := 2 * 60^5

theorem loss_ge_one : 1 ≤ loss := by norm_num [loss]

theorem multiplier_loss {m X K : ℕ} (hm : eligible X m) (hx : 1 ≤ X)
    (hl : 4 ≤ Real.log (X : ℝ)) (hlog : Real.log (X : ℝ) ≤ 60 * Real.log ((K : ℝ)+1)) :
    (m : ℝ) * Real.log (X : ℝ)^2 ≤ loss * (K : ℝ)^5 := by
  have hL : 0 ≤ Real.log (X : ℝ) := by linarith
  have hk : Real.log ((K : ℝ)+1) ≤ (K : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (K : ℝ)+1 by positivity)]
  have hu : (cap X : ℝ) < Real.log (X : ℝ)^3 + 1 :=
    Nat.ceil_lt_add_one (pow_nonneg hL 3)
  have hc : (m : ℝ) ≤ (cap X : ℝ) := by
    exact_mod_cast hm.2.1.trans (topM_le_cap hx hl)
  have hcube : 1 ≤ Real.log (X : ℝ)^3 := one_le_pow₀ (by linarith)
  have hmul : (m : ℝ) ≤ 2 * Real.log (X : ℝ)^3 := by linarith
  calc
    _ ≤ 2 * Real.log (X : ℝ)^3 * Real.log (X : ℝ)^2 :=
      mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = 2 * Real.log (X : ℝ)^5 := by ring
    _ ≤ 2 * (60 * (K : ℝ))^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL
        (hlog.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) 5) (by norm_num)
    _ = _ := by unfold loss; ring

theorem absorb_error {x j k n u R B : ℝ}
    (hx : 0 ≤ x) (hB : 0 < B) (hj : 0 ≤ j) (hk : 0 ≤ k) (hu : 0 ≤ u) (hr : 0 ≤ R)
    (hjx : j^20 ≤ x) (hnx : n^10 ≤ x) (hkx : k^50 ≤ x)
    (herr : u^5 ≤ B^5 * x^3 * n^5) (hml : R ≤ loss * k^5) :
    j^4 * u * R ≤ B * loss * x := by
  have hC : 0 < loss := lt_of_lt_of_le zero_lt_one loss_ge_one
  apply le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (by positivity)
  calc
    _ = (j^20)^2 * (u^5)^2 * R^10 := by ring
    _ ≤ x^2 * (B^5 * x^3 * n^5)^2 * (loss * k^5)^10 := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (pow_nonneg hj 20) hjx 2)
          (pow_le_pow_left₀ (pow_nonneg hu 5) herr 2) (sq_nonneg _) (sq_nonneg _))
        (pow_le_pow_left₀ hr hml 10) (pow_nonneg hr 10)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (B * loss)^10 * x^8 * (n^10 * k^50) := by ring
    _ ≤ (B * loss)^10 * x^8 * (x * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hnx hkx (pow_nonneg hk 50) hx) (by positivity)
    _ = _ := by ring

end FrontierPrime.SW
end
