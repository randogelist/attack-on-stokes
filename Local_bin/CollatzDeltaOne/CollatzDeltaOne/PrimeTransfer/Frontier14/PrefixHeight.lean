import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixWord

/-! Prefix prices and receiver heights. The weight w omits the suffix.
In the combined affine identity o is the offset multiplied by 2^l,
where l is the number of shortcut steps in the suffix. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- Only powers of exponent at most 569 need numerical comparison. -/
theorem ternary_band : (5/4:ℝ) * 2^31507 ≤ 3^19879 ∧ (3:ℝ)^19879 ≤ 2^31508 := by
  constructor
  · have a : (2:ℝ)^569 ≤ 3^359 := by norm_num
    have b : (5/4:ℝ) * 2^212 ≤ 3^134 := by norm_num
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) a 55) b
      (by positivity) (by positivity)
    rw [← pow_mul, ← pow_mul, mul_left_comm ((2:ℝ)^(569*55)) (5/4),
      ← pow_add, ← pow_add] at h
    exact h
  · have a : (3:ℝ)^253 ≤ 2^401 := by norm_num
    have b : (3:ℝ)^145 ≤ 2^230 := by norm_num
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) a 78) b
      (by positivity) (by positivity)
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h
    exact h

theorem weight_of_lower {u : ℕ} {w : ℝ} (hw : 1 ≤ 2^u * 3^20410 * w) : 0 ≤ w := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^u * 3^20410)
  rw [mul_zero]
  exact zero_le_one.trans hw

/-- Cross-multiplied slope bounds, after putting back the 531 marks. -/
theorem slopes {u : ℕ} {w : ℝ}
    (hw : 1 ≤ 2^u * 3^20410 * w) (hc : 3^20410 * w ≤ 2^55) :
    1 ≤ 2^(u+31508) * (3^531*w) ∧ (5/4 * 2^31452) * (3^531*w) ≤ 1 := by
  have h0 := weight_of_lower hw
  have factor : (3:ℝ)^20410 = 3^19879 * 3^531 := pow_add 3 19879 531
  constructor
  · calc
      _ ≤ 2^u * 3^20410 * w := hw
      _ = 2^u * 3^19879 * (3^531*w) := by rw [factor]; ac_rfl
      _ ≤ 2^u * 2^31508 * (3^531*w) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ternary_band.2 (by positivity)) (by positivity)
      _ = _ := by rw [← pow_add]
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^19879)
    calc
      _ = (5/4 * 2^31452) * (3^20410*w) := by rw [factor]; ac_rfl
      _ ≤ (5/4 * 2^31452) * 2^55 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (5/4:ℝ) * 2^31507 := by rw [mul_assoc, ← pow_add]
      _ ≤ _ := by rw [mul_one]; exact ternary_band.1

private theorem retain {a b c : ℝ} (h : 5*b ≤ c) (hs : c ≤ a+b) :
    c ≤ (5/4)*a := by
  linarith only [h, hs]

/-- At most one fifth of the lower threshold is lost to the affine
offset. The factor 5/4 is paid for by the lower ternary bound. -/
theorem net {y t l : ℕ} {w o : ℝ}
    (hy : 2^14233 ≤ y) (hu : y < 2^14274)
    (ho : 0 ≤ o) (hb : o ≤ 2^l * (2^7412-1))
    (ha : (3^531*w)*(t:ℝ)+o = 2^l*(y:ℝ)) :
    2^l * 2^14233 ≤ (5/4)*((3^531*w)*(t:ℝ)) ∧ (3^531*w)*(t:ℝ) < 2^l * 2^14274 := by
  have hlo : (2:ℝ)^14233 ≤ y := by exact_mod_cast hy
  have hhi : (y:ℝ) < 2^14274 := by exact_mod_cast hu
  have hsub : (0:ℝ) ≤ 2^7412-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have ho5 : (5:ℝ)*o ≤ 2^l * 2^14233 := by
    calc
      _ ≤ 5 * (2^l * (2^7412-1)) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = 2^l * (5 * (2^7412-1)) := mul_left_comm _ _ _
      _ ≤ 2^l * (2^3 * 2^7412) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by norm_num) (sub_le_self _ zero_le_one) hsub (by positivity))
        (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by decide)) (by positivity)
  constructor
  · exact retain ho5 ((mul_le_mul_of_nonneg_left hlo (by positivity : (0:ℝ) ≤ 2^l)).trans_eq ha.symm)
  · exact ((le_add_of_nonneg_right ho).trans_eq ha).trans_lt
      (mul_lt_mul_of_pos_left hhi (by positivity))

private theorem cast_interval {t a b : ℕ}
    (lo : (2:ℝ)^a ≤ t) (hi : (t:ℝ) < 2^b) : 2^a ≤ t ∧ t < 2^b := by
  constructor
  · exact_mod_cast lo
  · exact_mod_cast hi

/-- Shared form for the timed or the eventual prefix restriction.
All lengths enter through addition of natural exponents. -/
theorem height {y t k l u : ℕ} {w o : ℝ}
    (hy : 2^14233 ≤ y) (hu : y < 2^14274) (hk : k ≤ 6881)
    (hw : 1 ≤ 2^u * 3^20410 * w) (hc : 3^20410 * w ≤ 2^55)
    (ho : 0 ≤ o) (hb : o ≤ 2^l * (2^(k+531)-1))
    (ha : (3^531*w)*(t:ℝ)+o = 2^l*(y:ℝ)) :
    2^(31452+(l+14233)) ≤ t ∧ t < 2^((u+31508)+(l+14274)) := by
  have hcap : o ≤ 2^l * (2^7412-1) := hb.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show k+531 ≤ 7412 by omega)) le_rfl) (by positivity))
  obtain ⟨hl,hh⟩ := net hy hu ho hcap ha
  obtain ⟨hmin,hmax⟩ := slopes hw hc
  apply cast_interval
  · rw [pow_add (2:ℝ) 31452, pow_add (2:ℝ) l]
    calc
      _ ≤ 2^31452 * ((5/4)*((3^531*w)*(t:ℝ))) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = ((5/4 * 2^31452) * (3^531*w))*(t:ℝ) := by ac_rfl
      _ ≤ 1 * (t:ℝ) := mul_le_mul_of_nonneg_right hmax (by positivity)
      _ = _ := one_mul _
  · rw [pow_add (2:ℝ) (u+31508), pow_add (2:ℝ) l]
    calc
      _ = 1 * (t:ℝ) := (one_mul _).symm
      _ ≤ (2^(u+31508) * (3^531*w))*(t:ℝ) := mul_le_mul_of_nonneg_right hmin (by positivity)
      _ = 2^(u+31508) * ((3^531*w)*(t:ℝ)) := mul_assoc _ _ _
      _ < _ := mul_lt_mul_of_pos_left hh (by positivity)

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
