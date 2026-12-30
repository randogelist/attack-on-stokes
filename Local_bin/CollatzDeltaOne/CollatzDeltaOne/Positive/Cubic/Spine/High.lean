import CollatzDeltaOne.Positive.Cubic.Spine.Pay

/-!
The high-count test concerns v alone. Summing the inverse weights over
one complete period restores the fair measure on both v and z.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Cubic

open CollatzUniformPrefixBound Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

def high (b j y : ℕ) : ℝ :=
  ∑ v : Word b, ∑ z : Word j, if 9*b < 16 * wt v then pay (link v z) y else 0

private theorem high_nonnegative (b j y : ℕ) : 0 ≤ high b j y := by
  unfold high
  refine sum_nonneg fun v _ => sum_nonneg fun z _ => ?_
  by_cases hv : 9*b < 16 * wt v
  · rw [if_pos hv]
    unfold pay
    split
    · unfold charge
      positivity
    · exact le_rfl
  · rw [if_neg hv] <;> exact le_rfl

private theorem high_pay_sum {t : ℕ} (w : Word t) :
    (∑ y ∈ range (3^t), pay w y) = (3 : ℝ)^t / 2^t := by
  refine Eq.trans ?_ (mean_class t (wt w) (wt_le w) (offset w))
  refine sum_congr rfl ?_
  intro y _
  by_cases h : 2^t * y % 3^(wt w) = offset w % 3^(wt w) <;>
    simp [pay, legal, charge, h]

private theorem high_free_sum {b : ℕ} (j : ℕ) (v : Word b) :
    (∑ y ∈ range (3^(b+j)), ∑ z : Word j, pay (link v z) y) =
      (3 : ℝ)^(b+j) / 2^b := by
  rw [sum_comm]
  have hs : (∑ z : Word j, ∑ y ∈ range (3^(b+j)), pay (link v z) y) =
      ∑ _z : Word j, (3 : ℝ)^(b+j) / 2^(b+j) :=
    sum_congr rfl fun z _ => high_pay_sum (link v z)
  rw [hs, sum_const, card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Word j) : ℝ) = 2^j := by simp [Word, Fintype.card_fun]
  rw [hc, pow_add (2 : ℝ) b j]
  field_simp <;> ring

private theorem high_sum (b j : ℕ) :
    (∑ y ∈ range (3^(b+j)), high b j y) =
      (∑ v : Word b, if 9*b < 16 * wt v then (1 : ℝ) else 0) *
        ((3 : ℝ)^(b+j) / 2^b) := by
  unfold high
  rw [sum_comm, sum_mul]
  refine sum_congr rfl ?_
  intro v _
  by_cases hv : 9*b < 16 * wt v
  · simp only [if_pos hv, one_mul]
    exact high_free_sum j v
  · simp [hv]

theorem high_mean (b j : ℕ) :
    cylMean (b+j) (fun y => |high b j y|) ≤ (199/200 : ℝ)^b := by
  have ha (y : ℕ) : |high b j y| = high b j y :=
    abs_of_nonneg (high_nonnegative b j y)
  unfold cylMean
  simp only [ha]
  rw [high_sum]
  calc
    _ ≤ ((2 : ℝ)^b * (199/200 : ℝ)^b * ((3 : ℝ)^(b+j) / 2^b)) / (3 : ℝ)^(b+j) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (survival_tail b) (by positivity)) (by positivity)
    _ = _ := by field_simp <;> ring

theorem high_period (b j y : ℕ) : high b j (y % 3^(b+j)) = high b j y := by
  unfold high
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  have h0 : y % 3^(b+j) ≡ y [MOD 3^(b+j)] := Nat.mod_mod _ _
  have hx : y % 3^(b+j) ≡ y [MOD 3^wt (link v z)] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 3 (wt_le (link v z))) h0
  have ht : 2^(b+j) * (y % 3^(b+j)) % 3^wt (link v z) =
      2^(b+j) * y % 3^wt (link v z) := hx.mul_left _
  have he : legal (link v z) (y % 3^(b+j)) ↔ legal (link v z) y := by
    unfold legal
    rw [ht]
  by_cases h : legal (link v z) y
  · simp only [pay, if_pos (he.mpr h), if_pos h]
  · simp only [pay, if_neg (mt he.mp h), if_neg h]

end CollatzDeltaOne.Positive.Cubic
end
