import Frontdoor.CountingEdge
import Frontdoor.InteriorWeightEdge
import Frontdoor.GeometricGrowthEdge
import Frontdoor.ClippingCriterionEdge
import Frontdoor.EventualClippingEdge

/-!
# FRONTDOOR: summable logarithmic ceiling and digit-floor errors

On the eventual ceiling branch the weight logarithm differs from its
prescribed power logarithm by at most `q^(-a)`. Natural division loses at
most `2*w/r` in the digit logarithm, which on that branch is bounded by
`8*q^(-(2-a))`. Both inverse powers are summable for `0 < s < 1`.

The final summability statements have no clipping or summability premise.
Only their pointwise intermediate estimates retain clipping hypotheses.
Static source candidate; no Lean, Lake, or kernel execution was performed.
No additional axiom is introduced.
-/

open Filter

namespace NumberTheory.Frontdoor

theorem rounding_log_difference_bound (x y : ℝ)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    |Real.log y - Real.log x| ≤ 1 / x := by
  have hypos : 0 < y := hx.trans_le hxy
  have hnonneg : 0 ≤ Real.log y - Real.log x :=
    sub_nonneg.mpr ((Real.log_le_log_iff hx hypos).2 hxy)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hypos hx)
  rw [Real.log_div hypos.ne' hx.ne'] at hlog
  rw [abs_of_nonneg hnonneg]
  calc
    Real.log y - Real.log x ≤ y / x - 1 := hlog
    _ = (y - x) / x := by
      field_simp [hx.ne']
      <;> ring
    _ ≤ 1 / x := by
      apply (div_le_div_iff₀ hx hx).2
      exact mul_le_mul_of_nonneg_right (by linarith only [hy]) hx.le

theorem rounding_abs_log_le_two_mul_one_sub (x : ℝ)
    (hlo : (1 / 2 : ℝ) ≤ x) (hhi : x ≤ 1) :
    |Real.log x| ≤ 2 * (1 - x) := by
  have hx : 0 < x := by linarith only [hlo]
  have hnonpos : Real.log x ≤ 0 := Real.log_nonpos hx.le hhi
  have hlower : 1 - x⁻¹ ≤ Real.log x :=
    Real.one_sub_inv_le_log_of_pos hx
  have hprod : 0 ≤ (1 - x) * (2 * x - 1) :=
    mul_nonneg (sub_nonneg.mpr hhi) (by linarith only [hlo])
  have hquot : (1 - x) / x ≤ 2 * (1 - x) := by
    apply (div_le_iff₀ hx).2
    nlinarith only [hprod]
  rw [abs_of_nonpos hnonpos]
  calc
    -Real.log x ≤ x⁻¹ - 1 := by linarith only [hlower]
    _ = (1 - x) / x := by
      field_simp [hx.ne']
      <;> ring
    _ ≤ 2 * (1 - x) := hquot

theorem abs_weightLogError_le_rpow_of_clipping (b : ℕ) (s : ℝ) (n : ℕ)
    (hlo : (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s))
    (hhi : Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2) :
    |weightLogError b s n| ≤ (denom b n : ℝ) ^ (-exponent s) := by
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have hp : (0 : ℝ) < (denom b n : ℝ) ^ exponent s :=
    Real.rpow_pos_of_pos hq (exponent s)
  have hw := weight_rpow_bounds_of_clipping b s n hlo hhi
  have hbound := rounding_log_difference_bound
    ((denom b n : ℝ) ^ exponent s) (weight b s n : ℝ) hp hw.1 hw.2
  unfold weightLogError
  rw [← Real.log_rpow hq (exponent s), Real.rpow_neg hq.le]
  simpa only [one_div] using hbound

/-- The digit-floor estimate holds at every index and every real parameter. -/
theorem abs_digitLogError_le_weight_ratio
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    |digitLogError b s n| ≤ 2 * (weight b s n : ℝ) / (ratio b n : ℝ) := by
  have hwN : 0 < weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hMN : 2 ≤ alphabet b s n :=
    alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n)
  have hfloorN : alphabet b s n * weight b s n ≤ ratio b n :=
    Nat.div_mul_le_self (ratio b n) (weight b s n)
  have hfloorUpperN : ratio b n < (alphabet b s n + 1) * weight b s n :=
    (Nat.div_lt_iff_lt_mul hwN).1 (Nat.lt_succ_self _)
  let M : ℝ := (alphabet b s n : ℝ)
  let w : ℝ := (weight b s n : ℝ)
  let r : ℝ := (ratio b n : ℝ)
  have hw : 0 < w := by
    dsimp only [w]
    exact_mod_cast hwN
  have hM : 2 ≤ M := by
    dsimp only [M]
    exact_mod_cast hMN
  have hMpos : 0 < M := by linarith only [hM]
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast ratio_positive b n
  have hfloor : M * w ≤ r := by
    dsimp only [M, w, r]
    exact_mod_cast hfloorN
  have hfloorUpper : r < (M + 1) * w := by
    dsimp only [M, w, r]
    exact_mod_cast hfloorUpperN
  have htwice : r ≤ 2 * (M * w) := by
    calc
      r ≤ (M + 1) * w := hfloorUpper.le
      _ ≤ (2 * M) * w :=
        mul_le_mul_of_nonneg_right (by linarith only [hM]) hw.le
      _ = 2 * (M * w) := by ring
  have hulow : (1 / 2 : ℝ) ≤ M * w / r := by
    apply (le_div_iff₀ hr).2
    linarith only [htwice]
  have huhi : M * w / r ≤ 1 := by
    apply (div_le_iff₀ hr).2
    simpa only [one_mul] using hfloor
  have hlog : |Real.log (M * w / r)| ≤ 2 * (1 - M * w / r) :=
    rounding_abs_log_le_two_mul_one_sub _ hulow huhi
  have hrem : 1 - M * w / r ≤ w / r := by
    apply (le_div_iff₀ hr).2
    have hcancel : (M * w / r) * r = M * w := by
      field_simp [hr.ne']
    nlinarith only [hcancel, hfloorUpper]
  have heq : digitLogError b s n = Real.log (M * w / r) := by
    change Real.log M + Real.log w - Real.log r = Real.log (M * w / r)
    rw [Real.log_div (mul_pos hMpos hw).ne' hr.ne',
      Real.log_mul hMpos.ne' hw.ne']
  rw [heq]
  change |Real.log (M * w / r)| ≤ 2 * w / r
  calc
    |Real.log (M * w / r)| ≤ 2 * (1 - M * w / r) := hlog
    _ ≤ 2 * (w / r) := mul_le_mul_of_nonneg_left hrem (by norm_num)
    _ = 2 * w / r := by ring

theorem abs_digitLogError_le_rpow_of_clipping
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ)
    (hs : 0 ≤ exponent s)
    (hlo : (n + 3)^2 ≤ Nat.ceil ((denom b n : ℝ) ^ exponent s))
    (hhi : Nat.ceil ((denom b n : ℝ) ^ exponent s) ≤ ratio b n / 2) :
    |digitLogError b s n| ≤ 8 * (denom b n : ℝ) ^ (-(2 - exponent s)) := by
  let q : ℝ := (denom b n : ℝ)
  let x : ℝ := q ^ exponent s
  let w : ℝ := (weight b s n : ℝ)
  let r : ℝ := (ratio b n : ℝ)
  have hq : 0 < q := denom_cast_positive b n
  have hx : 0 < x := Real.rpow_pos_of_pos hq (exponent s)
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast ratio_positive b n
  have hq2 : 0 < q^2 := pow_pos hq 2
  have hw : w ≤ 2 * x :=
    (weight_rpow_mul_bounds_of_clipping b s n hs hlo hhi).2
  have hqr : q^2 ≤ 2 * r := by
    dsimp only [q, r]
    exact_mod_cast denom_sq_le_twice_ratio b hb n
  have hmajor : 2 * w / r ≤ 8 * x / q^2 := by
    apply (div_le_div_iff₀ hr hq2).2
    calc
      (2 * w) * q^2 ≤ (4 * x) * q^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hw]) hq2.le
      _ ≤ (4 * x) * (2 * r) :=
        mul_le_mul_of_nonneg_left hqr (mul_nonneg (by norm_num) hx.le)
      _ = (8 * x) * r := by ring
  have hpower : 8 * x / q^2 = 8 * q ^ (-(2 - exponent s)) := by
    dsimp only [x]
    rw [show -(2 - exponent s) = exponent s - 2 by ring,
      Real.rpow_sub hq (exponent s) (2 : ℝ), Real.rpow_two]
    ring
  calc
    |digitLogError b s n| ≤ 2 * w / r :=
      abs_digitLogError_le_weight_ratio b hb s n
    _ ≤ 8 * x / q^2 := hmajor
    _ = 8 * q ^ (-(2 - exponent s)) := hpower

theorem summable_weightLogError
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    Summable (weightLogError b s) := by
  have hsum := summable_denom_rpow_neg b hb (exponent s)
    (exponent_pos s hs.le ht)
  apply hsum.of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := eventual_interior_clipping b hb s hs ht
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  simpa only [Real.norm_eq_abs] using
    abs_weightLogError_le_rpow_of_clipping b s n (hN n hn).1 (hN n hn).2

theorem summable_digitLogError
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    Summable (digitLogError b s) := by
  have hsum : Summable (fun n : ℕ ↦
      8 * (denom b n : ℝ) ^ (-(2 - exponent s))) :=
    (summable_denom_rpow_neg b hb (2 - exponent s)
      (sub_pos.mpr (exponent_lt_two s hs))).mul_left 8
  apply hsum.of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := eventual_interior_clipping b hb s hs ht
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  simpa only [Real.norm_eq_abs] using
    abs_digitLogError_le_rpow_of_clipping b hb s n
      (exponent_nonneg s hs.le ht.le) (hN n hn).1 (hN n hn).2

end NumberTheory.Frontdoor
