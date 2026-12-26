import Spine.OddHarmonic
import Spine.CosineBound

/-! A reciprocal-coefficient odd cosine trial. All modes remain at least
the cosine of the supplied angle on the two end intervals after taking absolute values. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def reciprocalOdd (i : ℕ) : ℝ := 1 / (((2*i+1 : ℕ) : ℝ))

theorem reciprocalOdd_cost (K : ℕ) :
    oddCost reciprocalOdd K = Real.pi / 2 * oddHarmonic K := by
  unfold oddCost oddHarmonic
  apply congrArg (fun z => Real.pi / 2 * z)
  refine Finset.sum_congr rfl ?_
  intro i _
  have hp : 0 < ((2*i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [reciprocalOdd, pow_two, ← mul_assoc, mul_div_cancel₀ _ hp.ne', one_mul]

theorem reciprocalOdd_pointwise {t x : ℝ} {K : ℕ}
    (hs : (K : ℝ) * t ≤ 1 / 6) (hx : x ∈ Icc (0 : ℝ) (Real.pi*t/2)) :
    oddHarmonic K * (Real.sqrt 3 / 2) ≤ oddWave reciprocalOdd K x := by
  rw [oddHarmonic, oddWave, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hp : 0 < ((2*i+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have he : ((2*i+1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
    have := Finset.mem_range.mp hi
    exact_mod_cast (show 2*i+1 ≤ 2*K by omega)
  have hm : ((2*i+1 : ℕ) : ℝ) * x ≤ Real.pi / 6 := by
    have hh := mul_le_mul he hx.2 hx.1 (mul_nonneg zero_le_two (Nat.cast_nonneg K))
    linarith only [hh, mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hp.le hx.1)
    (show Real.pi / 6 ≤ Real.pi by linarith only [Real.pi_pos]) hm
  rw [Real.cos_pi_div_six] at hc
  rw [reciprocalOdd]
  exact mul_le_mul_of_nonneg_left hc (one_div_pos.mpr hp).le

theorem oddHarmonic_bound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {K : ℕ}
    (hs : (K : ℝ) * t ≤ 1 / 6) : 3 / 2 * t * oddHarmonic K ≤ oddCosRecip t := by
  have hn : 0 ≤ oddHarmonic K :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  rcases hn.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact (oddCosRecip_bounds ht).1.le
  have hc := (continuous_oddWave reciprocalOdd K).pow 2
  have hi : (∫ _ in (0 : ℝ)..(Real.pi*t/2), (oddHarmonic K * (Real.sqrt 3 / 2))^2) ≤
      ∫ x in (0 : ℝ)..(Real.pi*t/2), (oddWave reciprocalOdd K x)^2 := by
    refine intervalIntegral.integral_mono_on (half_pos (mul_pos Real.pi_pos ht.1)).le
      intervalIntegrable_const (hc.intervalIntegrable _ _) ?_
    intro x hx
    exact pow_le_pow_left₀ (mul_nonneg hp.le (div_nonneg (Real.sqrt_nonneg _) zero_le_two)) (reciprocalOdd_pointwise hs hx) 2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hh := oddWave_tail reciprocalOdd K ht
  rw [reciprocalOdd_cost] at hh
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hi
  apply le_of_mul_le_mul_right _ (mul_pos Real.pi_div_two_pos hp)
  linarith only [hi, hh]

end SteklovOdd
