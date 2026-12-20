import FRONTIER_PRIME.AxisUnit.Defs

/-! The first Poisson sample controls the three zero sums throughout the
open strip. Only finitely many indices can have first sample at least 1/5,
so no lower bound on the real parts of all zeros is needed. -/

namespace FrontierPrime.AU
set_option autoImplicit false

private theorem first_sample_tail {z : ℂ} (hz : TheEndOfRH.InCriticalStrip z)
    (hp : UC.poisson 1 z < 1 / 5) :
    1 ≤ z.im ^ 2 ∧ 2 / z.im ^ 2 ≤ 10 * UC.poisson 1 z := by
  simp only [UC.poisson, Nat.cast_one, mul_one] at hp ⊢
  have hlo : 1 ≤ 2 - z.re := by linarith only [hz.2]
  have hhi : (2 - z.re) ^ 2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hlo]) (by linarith only [hz.1]) 2
      _ = 4 := by norm_num
  have hd : 0 < (2 - z.re) ^ 2 + z.im ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith only [hlo]) 2) (sq_nonneg _)
  have him : 1 ≤ z.im ^ 2 := by
    linarith only [hlo, hhi, (div_lt_iff₀ hd).mp hp]
  have hy : 0 < z.im ^ 2 := zero_lt_one.trans_le him
  refine ⟨him, ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ hy hd]
  linarith only [hhi, him, le_mul_of_one_le_left hy.le hlo]

private theorem reciprocal_bound {z : ℂ} (h0 : 0 ≤ z.re) (h2 : z.re ≤ 2)
    (hy : 0 < z.im ^ 2) : ‖(1 / z).re‖ ≤ 2 / z.im ^ 2 := by
  have hd : z.im ^ 2 ≤ Complex.normSq z := by
    rw [Complex.normSq_apply, pow_two]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  rw [Real.norm_eq_abs, one_div, Complex.inv_re, abs_of_nonneg (div_nonneg h0 (hy.le.trans hd))]
  exact (div_le_div_of_nonneg_right h2 (hy.le.trans hd)).trans
    (div_le_div_of_nonneg_left (by norm_num) hy hd)

private theorem envelope_bound {z : ℂ} (hz : TheEndOfRH.InCriticalStrip z)
    (hp : UC.poisson 1 z < 1 / 5) :
    ‖(1 : ℝ) / ‖z * (z + 1)‖‖ ≤ 10 * UC.poisson 1 z ∧
    ‖(1 / z).re‖ ≤ 10 * UC.poisson 1 z ∧
    ‖(1 / (z + 1)).re‖ ≤ 10 * UC.poisson 1 z := by
  obtain ⟨him, hb⟩ := first_sample_tail hz hp
  have hy : 0 < z.im ^ 2 := zero_lt_one.trans_le him
  have hi : (z + 1).im = z.im := by simp
  have hr : (z + 1).re = z.re + 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · have hd : z.im ^ 2 ≤ ‖z * (z + 1)‖ := by
      have hplus := Complex.abs_im_le_norm (z + 1)
      rw [hi] at hplus
      rw [← sq_abs, pow_two, norm_mul]
      exact mul_le_mul (Complex.abs_im_le_norm z) hplus (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one (norm_nonneg (z * (z + 1))))]
    exact ((one_div_le_one_div_of_le hy hd).trans
      (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hy.le)).trans hb
  · exact (reciprocal_bound (z := z) hz.1.le (by linarith only [hz.2]) hy).trans hb
  · have h := reciprocal_bound (z := z + 1) (by linarith only [hr, hz.1])
      (by linarith only [hr, hz.2]) (by rw [hi]; exact hy)
    rw [hi] at h
    exact h.trans hb

theorem zero_envelope {m n : ℕ} {F : TheEndOfRH.DedekindContinuation (ES.KField m n)}
    (h : UC.AxisIdentity F) :
    Summable (fun i : UC.ZeroIndex F => 1 / ‖UC.zeroValue F i * (UC.zeroValue F i + 1)‖) ∧
    Summable (fun i : UC.ZeroIndex F => (1 / UC.zeroValue F i).re) ∧
    Summable (fun i : UC.ZeroIndex F => (1 / (UC.zeroValue F i + 1)).re) := by
  obtain ⟨_, _, hZ⟩ := h 1 le_rfl
  have hs := hZ.summable
  have hs10 := hs.mul_left 10
  have hev := hs.tendsto_cofinite_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 5)
  have hbound (i : UC.ZeroIndex F) (hp : UC.poisson 1 (UC.zeroValue F i) < 1 / 5) :=
    envelope_bound (z := UC.zeroValue F i) i.1.property.1 hp
  exact ⟨Summable.of_norm_bounded_eventually hs10 (hev.mono fun i hp => (hbound i hp).1),
    Summable.of_norm_bounded_eventually hs10 (hev.mono fun i hp => (hbound i hp).2.1),
    Summable.of_norm_bounded_eventually hs10 (hev.mono fun i hp => (hbound i hp).2.2)⟩

end FrontierPrime.AU
