import FRONTIER_PRIME.Spine.SplitRows
import FRONTIER_PRIME.Spine.Triple

/-!
# A common logarithmic cutoff

At this cutoff the first-step rows lie inside the multiplier range.
The discarded ancestors cost at most twice the window scale divided
by the cube of its logarithm.
-/

set_option autoImplicit false

namespace FrontierPrime

noncomputable def cap (X : ℕ) : ℕ :=
  ⌈Real.log (X : ℝ) ^ 3⌉₊

private theorem scale_log_pos {X : ℕ} (hX : 1 ≤ X) (hL : 4 ≤ Real.log (X : ℝ)) :
    0 < Real.log (X : ℝ) :=
  lt_of_le_of_ne (Real.log_nonneg (by exact_mod_cast hX)) (by intro he; linarith)

private theorem scale_log_two : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem cap_pos {X : ℕ} (hX : 1 ≤ X) (hL : 4 ≤ Real.log (X : ℝ)) :
    1 ≤ cap X := by
  unfold cap
  exact Nat.one_le_ceil_iff.mpr (pow_pos (scale_log_pos hX hL) 3)

theorem loglog_one {X : ℕ} (hX : 1 ≤ X) (hL : 4 ≤ Real.log (X : ℝ)) :
    1 ≤ Real.log (Real.log (X : ℝ)) := by
  apply (Real.le_log_iff_exp_le (scale_log_pos hX hL)).mpr
  linarith [Real.exp_one_lt_three]

theorem topM_le_cap {X : ℕ} (hX : 1 ≤ X) (hL : 4 ≤ Real.log (X : ℝ)) :
    topM X ≤ cap X := by
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have h1 : 1 ≤ Real.log (X : ℝ) := by linarith
  unfold topM cap
  apply Nat.floor_le_of_le
  refine le_trans ?_ (Nat.le_ceil (Real.log (X : ℝ) ^ 3))
  apply (Real.sqrt_le_left (pow_nonneg (scale_log_pos hX hL).le 3)).mpr
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne']
  calc
    Real.log 2 + Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
      nlinarith [scale_log_two, sq_nonneg (Real.log (X : ℝ) - 2)]
    _ ≤ (Real.log (X : ℝ) ^ 3) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1 (by decide)

theorem log_cap_le {X : ℕ} (hX : 1 ≤ X) (hL : 4 ≤ Real.log (X : ℝ)) :
    1 + Real.log (cap X : ℝ) ≤ 6 * Real.log (Real.log (X : ℝ)) := by
  have hpos := scale_log_pos hX hL
  have hcpos : (0 : ℝ) < cap X := Nat.cast_pos.mpr (cap_pos hX hL)
  have hc : (cap X : ℝ) ≤ 2 * Real.log (X : ℝ) ^ 3 := by
    have hu : (cap X : ℝ) < Real.log (X : ℝ) ^ 3 + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg hpos.le 3)
    have hcube : 1 ≤ Real.log (X : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have hlog := Real.log_le_log hcpos hc
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 3 hpos.ne'),
    Real.log_pow] at hlog
  norm_num at hlog
  linarith [scale_log_two, loglog_one hX hL]

theorem small_cost {X : ℕ} (hX : 1 ≤ X) (hL : 4 ≤ Real.log (X : ℝ)) :
    (smallAncestors X (cap X) : ℝ) ≤ 2 * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  have hcount : smallAncestors X (cap X) ≤ (2 * X) / cap X := by
    have hinterval (n : ℕ) : (Finset.Icc 3 n).card ≤ n := by
      rw [Nat.card_Icc]
      omega
    unfold smallAncestors smallAncestorSet
    exact (Finset.card_filter_le _ _).trans (hinterval ((2 * X) / cap X))
  have hprod : smallAncestors X (cap X) * cap X ≤ 2 * X :=
    (Nat.le_div_iff_mul_le (cap_pos hX hL)).mp hcount
  apply (le_div_iff₀ (pow_pos (scale_log_pos hX hL) 3)).mpr
  calc
    _ ≤ (smallAncestors X (cap X) : ℝ) * (cap X : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.log (X : ℝ) ^ 3)) (Nat.cast_nonneg _)
    _ ≤ 2 * (X : ℝ) := by exact_mod_cast hprod

end FrontierPrime
