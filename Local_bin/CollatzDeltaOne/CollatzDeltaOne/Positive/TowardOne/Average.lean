import CollatzDeltaOne.Positive.TowardOne.Fast
import CollatzDeltaOne.Positive.TowardOne.Square
import CollatzDeltaOne.Positive.TowardOne.Median

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Average
open CollatzDeltaOne.Positive.Effective CollatzDeltaOne.Positive.TowardOne.Early
open CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open Filter Topology
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem histogram {R : ℕ} (hR : 1 ≤ R)
    (att : ∀ i n h : ℕ, R ≤ i → n = 4*i/5 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)),
        (∀ w ∈ S, wt w ≤ i) →
        (6:ℝ)^10 * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2) :
    0 ≤ totalTen R ∧ ∀ t : ℕ, 1 ≤ t →
      (t:ℝ)^8 * err t ≤ totalTen R * (2:ℝ)^t := by
  refine Square.joint_bound_from 8 (priceTen R) ?_
  exact coeff_early 10 R hR att

private def slope : ℝ := rateScale * (128:ℝ)^10 * (3*(3^128+1))

private def fixedCost : ℝ :=
  rateScale * (128:ℝ)^10 *
    (4 * geom 10 (3/4) + 3*(3^128+1) * (2 * outsideCost 10)) +
  rateScale * geom 8 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^550 ∧ slope * (129/128)^10 + 1 ≤ 25 * (2:ℝ)^365 := by
  have f₁₀ : Nat.factorial 10 = 3628800 := by decide
  have f₈ : Nat.factorial 8 = 40320 := by decide
  have e₁₀ : ConditionalClosure.Reciprocal20.expConstant 10 = (2:ℝ)^10 * 3628800 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₀, Nat.cast_ofNat]
  have e₈ : ConditionalClosure.Reciprocal20.expConstant 8 = (2:ℝ)^8 * 40320 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₈, Nat.cast_ofNat]
  norm_num [fixedCost, slope, rateScale, outsideCost, geom, e₁₀, e₈]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^550 ≤ (R:ℝ)^10) :
    rateScale * totalTen R + rateScale * geom 8 (99/100) ≤
      25 * (2:ℝ)^365 * (R:ℝ)^10 := by
  have hu : 0 ≤ slope := by unfold slope rateScale; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^10 + fixedCost := by
      unfold slope fixedCost totalTen priceTen
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^10 + (R:ℝ)^10 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 10) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^10 + 1) * (R:ℝ)^10 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 550 ≤ n*10)
    (he : 365 + n*10 ≤ d*6) :
    rateScale * totalTen (2^n) + rateScale * geom 8 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^6 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^550 ≤ (((2^n:ℕ):ℝ))^10 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) n 10,
    ← pow_mul (2:ℝ) d 6, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by norm_num)

theorem close {D : ℕ}
    (hD : 500 ≤ D) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → (t:ℝ)^8 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^8 * (99/100:ℝ)^n ≤ B)
    (hc : rateScale*A + rateScale*B ≤ 25*(D:ℝ)^6) :
    ∃ δ : ℝ, floorAt (Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ rateScale := by unfold rateScale; positivity
  refine Median.close_at_rank (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := TowardOne.tailCostAt 5 D A B) (by unfold TowardOne.tailCostAt; positivity)
    ?_ (TowardOne.linear_rate_at 5 hD he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [TowardOne.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

end CollatzDeltaOne.Positive.TowardOne.Average
end
