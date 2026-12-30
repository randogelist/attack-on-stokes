import CollatzPrefixCount.Spine.ShellSum
import CollatzPrefixCount.Spine.Moment
import CollatzPrefixCount.Spine.Numeric

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ConditionalClosure.Reciprocal20
open CollatzAP
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Convert an integral power inequality to a real moment estimate. -/
theorem potential_weight {K : ℕ} (hK : 0 < K) {u z s : ℝ} (hu : 0 < u)
    (hz : 0 ≤ z) (hs : 0 ≤ s) (h : u ^ K ≤ u * z ^ K) :
    u ^ (s * (1 - 1 / (K : ℝ))) ≤ z ^ s := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have he : (K : ℝ) * (s / K) = s := by field_simp
  have hw := Real.rpow_le_rpow (pow_nonneg hu.le K) h (div_nonneg hs hk.le)
  rw [Real.mul_rpow hu.le (pow_nonneg hz K), ← Real.rpow_natCast_mul hu.le,
    ← Real.rpow_natCast_mul hz, he] at hw
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hu (s / K))
  rw [← Real.rpow_add hu, show s / K + s * (1 - 1 / (K : ℝ)) = s by ring]
  exact hw

theorem slow_site_weight {K j y : ℕ} (hK : 0 < K)
    (hy : y ∈ Finset.Ico (2^j) (2^(j+1))) (hm : slow K y)
    {s : ℝ} (hs : 0 ≤ s) :
    ((2 : ℝ) ^ (s * (1 - 1 / (K : ℝ)))) ^ j ≤
      (3 : ℝ) ^ s * ((3 : ℝ) ^ s) ^ recordOdds j y := by
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hy
  have hj := Nat.log_eq_of_pow_le_of_lt_pow hl hh
  unfold slow at hm
  rw [hj] at hm
  have hn : ((2 : ℕ) ^ j)^K ≤ 2 ^ j * (3 * 3 ^ recordOdds j y)^K :=
    (Nat.pow_le_pow_left hl K).trans
      (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (shell_image_bound hy) K)))
  have hr : ((2 : ℝ) ^ j)^K ≤ 2 ^ j * (3 * 3 ^ recordOdds j y)^K := by
    exact_mod_cast hn
  have h := potential_weight hK (u := (2 : ℝ)^j) (z := 3 * (3 : ℝ)^recordOdds j y)
    (by positivity) (by positivity) hs hr
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (recordOdds j y)),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3),
    mul_comm (j : ℝ), mul_comm (recordOdds j y : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] at h
  exact h

theorem slow_shell {K : ℕ} (hK : 0 < K) {s g : ℝ} (hs : 0 ≤ s)
    (margin : 1 + (3 : ℝ) ^ s ≤ 2 * (2 : ℝ) ^ (s * (1 - 1 / (K : ℝ)) - g))
    (j : ℕ) :
    (∑ y ∈ (Finset.Ico (2^j) (2^(j+1))).filter (slow K), (y : ℝ)⁻¹) ≤
      (3 : ℝ) ^ s * ((2 : ℝ) ^ (-g)) ^ j := by
  let w := (3 : ℝ) ^ s
  let b := (2 : ℝ) ^ (s * (1 - 1 / (K : ℝ)))
  let q := (2 : ℝ) ^ (-g)
  let I := Finset.Ico ((2 : ℕ)^j) (2^(j+1))
  have hw : 0 < w := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hbq : 1 + w ≤ 2 * b * q := by
    rw [sub_eq_add_neg _ g, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← mul_assoc] at margin
    exact margin
  refine le_of_mul_le_mul_right ?_ (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hb) j)
  calc
    _ ≤ ∑ y ∈ I.filter (slow K), w * w ^ recordOdds j y := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hi, hslow⟩ := Finset.mem_filter.mp hy
      have hlow : (2 : ℝ)^j ≤ y := by
        exact_mod_cast (Finset.mem_Ico.mp hi).1
      have hpos : 0 < (y : ℝ) := lt_of_lt_of_le (by positivity) hlow
      have hfrac : (y : ℝ)⁻¹ * 2 ^ j ≤ 1 := by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).mpr hlow
      rw [mul_pow, ← mul_assoc]
      exact (mul_le_of_le_one_left (pow_pos hb j).le hfrac).trans
        (slow_site_weight hK hi hslow hs)
    _ ≤ ∑ y ∈ I, w * w ^ recordOdds j y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro y _ _
      positivity
    _ = w * (1 + w)^j := by rw [← Finset.mul_sum, ← shell_moment w j]
    _ ≤ w * (2 * b * q)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbq j) hw.le
    _ = _ := by
      change w * (2 * b * q)^j = w * q^j * (2*b)^j
      rw [mul_pow (2*b) q j]
      ring

theorem short_tail_exists : ∃ A : ℝ, 0 ≤ A ∧ ShortTail A := by
  have hn : 1 + (3 : ℝ) ^ ((21 : ℝ) / 43) ≤ 2 * (2 : ℝ) ^
      (((21 : ℝ) / 43) * (1 - 1 / ((524288 : ℕ) : ℝ)) - 5004 / 100000) := by
    rw [Nat.cast_ofNat]
    exact parity_numeric
  have hK : 0 < (524288 : ℕ) := by norm_num
  have hs := slow_shell hK (by norm_num : (0 : ℝ) ≤ 21 / 43) hn
  obtain ⟨C, hC, hmass⟩ := slow_mass_of_shell (W := (3 : ℝ) ^ ((21 : ℝ) / 43)) (by positivity) hs
  have hp := timeFactor_pos 524288
  refine ⟨_, ?_, slow_mass_short hK hC hmass⟩
  positivity

end ConditionalClosure.Reciprocal20
end
