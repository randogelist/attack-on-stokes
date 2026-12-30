import CollatzDeltaOne.Positive.Spine.EffectiveJoint
import CollatzDeltaOne.Positive.Spine.Rate

/-!
The joint histogram loses three powers. At order nine we can still
remove five powers at the start of the sum and keep four for the
existing summable error estimate. No large numeral is evaluated.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Trimmed.Optimized
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 650

def price (R : ℕ) : ℝ := ((R:ℝ)+1)^12 + 2 * outsideCost 12

def total (R : ℕ) : ℝ :=
  (128:ℝ)^12 * (4 * geom 12 (3/4) + 3*(3^128+1) * price R)

private def budgetCap : ℝ :=
  rateScale * (128:ℝ)^12 *
    (4 * geom 12 (3/4) + 3*(3^128+1) * ((2:ℝ)^12 + 2 * outsideCost 12)) +
  rateScale * geom 9 (99/100)

private theorem budgetCap_le : budgetCap ≤ 25 * (2:ℝ)^546 := by
  have f₁₂ : Nat.factorial 12 = 479001600 := by decide
  have f₉ : Nat.factorial 9 = 362880 := by decide
  have e₁₂ : ConditionalClosure.Reciprocal20.expConstant 12 = (2:ℝ)^12 * 479001600 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₂, Nat.cast_ofNat]
  have e₉ : ConditionalClosure.Reciprocal20.expConstant 9 = (2:ℝ)^9 * 362880 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₉, Nat.cast_ofNat]
  norm_num [budgetCap, rateScale, outsideCost, geom, e₁₂, e₉]

private theorem budget_for (n : ℕ) :
    rateScale * total (2^n) + rateScale * geom 9 (99/100) ≤
      25 * ((2:ℝ)^(n*2+91))^6 := by
  have hs : 0 ≤ rateScale := by unfold rateScale; positivity
  have ha := (geom_bound 12 (by norm_num : (0:ℝ) < 3/4) (by norm_num)).1
  have hb := (geom_bound 12 (by norm_num : (0:ℝ) < 999/1000) (by norm_num)).1
  have hc := (geom_bound 9 (by norm_num : (0:ℝ) < 99/100) (by norm_num)).1
  have ho : 0 ≤ outsideCost 12 := by unfold outsideCost; positivity
  unfold total price
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add (2:ℝ) (n*2) 91, pow_mul (2:ℝ) n 2]
  have hx : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  generalize (2:ℝ)^n = x at hx ⊢
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have pad (a : ℝ) (h : 0 ≤ a) : a ≤ a * x^12 :=
    le_mul_of_one_le_right h (one_le_pow₀ hx)
  have hp : (x+1)^12 ≤ 2^12*x^12 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hx]) _
  calc
    _ ≤ rateScale * ((128:ℝ)^12 *
          (4 * geom 12 (3/4) * x^12 +
            3*(3^128+1) * (2^12*x^12 + 2 * outsideCost 12 * x^12))) +
          rateScale * geom 9 (99/100) * x^12 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (pad _ (by positivity)) (mul_le_mul_of_nonneg_left
          (add_le_add hp (pad _ (by positivity))) (by positivity))) (by positivity)) hs)
        (pad _ (by positivity))
    _ = budgetCap * x^12 := by unfold budgetCap; ring
    _ ≤ (25 * (2:ℝ)^546) * x^12 :=
      mul_le_mul_of_nonneg_right budgetCap_le (by positivity)
    _ = _ := by ring

theorem budget :
    rateScale * total (2^258197) + rateScale * geom 9 (99/100) ≤
      25 * ((2:ℝ)^516485)^6 :=
  budget_for 258197

end CollatzDeltaOne.Positive.Trimmed.Optimized
end
