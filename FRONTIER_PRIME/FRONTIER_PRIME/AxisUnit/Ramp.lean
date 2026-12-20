import FRONTIER_PRIME.AxisUnit.Defs

/-! The truncated linear ramp contributes one inverse power to each
scaled moment. In the height variable it becomes the positive part of x - a. -/

namespace FrontierPrime.AU
set_option autoImplicit false

private theorem ramp_integral (p : ℕ) {u : ℝ} (hu : 0 < u) :
    ((p : ℝ) + 1) * ((p : ℝ) + 1 + 1) *
      (∫ t : ℝ in (0 : ℝ)..u⁻¹, t ^ p - u * t ^ (p + 1)) = (u ^ (p + 1))⁻¹ := by
  have hf : Continuous (fun t : ℝ => t ^ p) := by fun_prop
  have hg : Continuous (fun t : ℝ => u * t ^ (p + 1)) := by fun_prop
  have hpow : u * (u⁻¹) ^ (p + 1 + 1) = (u⁻¹) ^ (p + 1) := by
    rw [pow_succ _ (p + 1), mul_left_comm, mul_inv_cancel₀ hu.ne', mul_one]
  have cancel (x y : ℝ) (hx : 0 < x) :
      x * (x + 1) * (y / x - y / (x + 1)) = y := by
    have hx' : 0 < x + 1 := by linarith
    field_simp <;> ring
  rw [intervalIntegral.integral_sub
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 u⁻¹)
      (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 u⁻¹),
    intervalIntegral.integral_const_mul, integral_pow p, integral_pow (p + 1),
    zero_pow (show p + 1 ≠ 0 by omega), zero_pow (show p + 1 + 1 ≠ 0 by omega),
    sub_zero, sub_zero, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, hpow, ← inv_pow]
  exact cancel _ _ (by positivity)

theorem ramp_moment (k : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    scale k * moment k (ramp a) = ((a : ℝ) ^ (2 * (k + 2)))⁻¹ := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hpos : (0 : ℝ) < a := by linarith
  have hi : (0 : ℝ) ≤ (a : ℝ)⁻¹ := (inv_pos.mpr hpos).le
  have hi' : (a : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  let F : ℝ → ℝ := fun t => t ^ (2 * k) * ramp a t
  have hc : Continuous F := by
    unfold F ramp
    fun_prop
  have hl : (∫ t : ℝ in (0 : ℝ)..(a : ℝ)⁻¹, F t) =
      ∫ t : ℝ in (0 : ℝ)..(a : ℝ)⁻¹, t ^ (2 * k + 3) - (a : ℝ) * t ^ (2 * k + 3 + 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hi] at ht
    have hat : (a : ℝ) * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht.2 hpos.le).trans (mul_inv_cancel₀ hpos.ne').le
    dsimp only [F, ramp]
    rw [max_eq_left (sub_nonneg.mpr hat), pow_succ t (2 * k + 3), pow_add t (2 * k) 3]
    ring
  have hr : (∫ t : ℝ in (a : ℝ)⁻¹..1, F t) = 0 := by
    calc
      _ = ∫ _ : ℝ in (a : ℝ)⁻¹..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hi'] at ht
        have hat : 1 ≤ (a : ℝ) * t :=
          (mul_inv_cancel₀ hpos.ne').symm.le.trans (mul_le_mul_of_nonneg_left ht.1 hpos.le)
        simp only [F, ramp, max_eq_right (sub_nonpos.mpr hat), mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hs : s k = ((2 * k + 3 : ℕ) : ℝ) + 1 := by
    unfold s
    push_cast
    ring
  unfold scale moment
  change s k * (s k + 1) * (∫ t : ℝ in (0 : ℝ)..1, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (a : ℝ)⁻¹)
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (a : ℝ)⁻¹ 1),
    hl, hr, add_zero, hs, show 2 * (k + 2) = 2 * k + 3 + 1 by omega]
  exact ramp_integral (2 * k + 3) hpos

private theorem ramp_height (a : ℕ) {x : ℝ} (hx : 0 < x) :
    atHeight (ramp a) x = max (x - (a : ℝ)) 0 := by
  unfold atHeight ramp
  rcases le_total x (a : ℝ) with h | h
  · have hh := mul_le_mul_of_nonneg_right h (inv_pos.mpr hx).le
    rw [mul_inv_cancel₀ hx.ne'] at hh
    rw [max_eq_right (sub_nonpos.mpr hh), max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]
  · have hh := mul_le_mul_of_nonneg_right h (inv_pos.mpr hx).le
    rw [mul_inv_cancel₀ hx.ne'] at hh
    rw [max_eq_left (sub_nonneg.mpr hh), max_eq_left (sub_nonneg.mpr h)]
    field_simp <;> ring

theorem ramp_read {v a : ℕ} (hv : 2 ≤ v) (ha : 2 ≤ a) :
    readout v (ramp a) = if a ≤ v then 1 else 0 := by
  have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  rw [readout, ramp_height a (by linarith : 0 < (v : ℝ) + 1),
    ramp_height a (by linarith : 0 < (v : ℝ)), ramp_height a (by norm_num : (0 : ℝ) < 2),
    ramp_height a (by norm_num : (0 : ℝ) < 1),
    max_eq_right (sub_nonpos.mpr ha'),
    max_eq_right (sub_nonpos.mpr (by linarith : (1 : ℝ) ≤ a))]
  by_cases h : a ≤ v
  · have h' : (a : ℝ) ≤ v := by exact_mod_cast h
    rw [if_pos h, max_eq_left (sub_nonneg.mpr (by linarith : (a : ℝ) ≤ (v : ℝ) + 1)),
      max_eq_left (sub_nonneg.mpr h')]
    ring
  · have h' : (v : ℝ) + 1 ≤ a := by exact_mod_cast (show v + 1 ≤ a by omega)
    rw [if_neg h, max_eq_right (sub_nonpos.mpr h'),
      max_eq_right (sub_nonpos.mpr (by linarith : (v : ℝ) ≤ a))]
    ring

theorem ramp_bound {a : ℕ} (ha : 1 ≤ a) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |ramp a t| ≤ ((a : ℝ) ^ 2)⁻¹ := by
  have hpos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ht0 : 0 ≤ t := ht.1
  unfold ramp
  rcases le_total ((a : ℝ) * t) 1 with h | h
  · have ht' : t ≤ (a : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos, mul_comm]
      exact h
    rw [max_eq_left (sub_nonneg.mpr h),
      abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (sub_nonneg.mpr h))]
    calc
      _ ≤ t ^ 3 := mul_le_of_le_one_right (pow_nonneg ht0 _)
        (sub_le_self _ (mul_nonneg hpos.le ht0))
      _ ≤ t ^ 2 := by
        rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
        exact mul_le_of_le_one_right (sq_nonneg t) ht.2
      _ ≤ ((a : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ ht0 ht' 2
      _ = _ := inv_pow _ _
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, abs_zero]
    positivity

end FrontierPrime.AU
