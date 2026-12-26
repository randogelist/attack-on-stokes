import Spine.PairLayer
import Spine.PairFold
import Spine.FirstCost
import Spine.HalfScreen
import Mathlib.Analysis.Real.Pi.Bounds

/-! At large fractions the full square suffices for a substantial
second harmonic. For smaller coefficients the first cosine threshold
still works, using the layer estimate to pay for the change in signs. -/

namespace SteklovOdd

private theorem pair_large_level {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : 3 / 5 ≤ t) :
    Real.cos (Real.pi * t / 2) ^ 2 ≤ 2 / 5 := by
  have hs := Real.le_sin_mul (x := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi * (3 / 5) by linarith only [Real.pi_pos])
    (show Real.pi * t ≤ Real.pi from mul_le_of_le_one_right Real.pi_pos.le ht.2.le)
    (mul_le_mul_of_nonneg_left ht' Real.pi_pos.le)
  rw [show Real.pi * (3 / 5) = Real.pi / 2 + Real.pi / 2 * (1 / 5) by ring,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at hc
  have hd := Real.cos_two_mul (Real.pi * t / 2)
  rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at hd
  linarith only [hs, hc, hd]

private theorem pair_second_integral (b : ℝ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), 2 * (b * Real.cos (2 * x)) ^ 2) =
      Real.pi / 2 * b ^ 2 := by
  have hc : Continuous (fun x : ℝ => 2 * (b * Real.cos (2 * x)) ^ 2) :=
    continuous_const.mul ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow 2)
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => (z + Real.sin (4 * z) / 4) * b ^ 2)
      (2 * (b * Real.cos (2 * x)) ^ 2) x := by
    have he : 2 * (b * Real.cos (2 * x)) ^ 2 =
        (1 + Real.cos (4 * x) * (4 * 1) / 4) * b ^ 2 := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul (2 * x)]
      ring
    rw [he]
    exact ((hasDerivAt_id' x).add
      (((hasDerivAt_id' x).const_mul 4).sin.div_const 4)).mul_const (b ^ 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), show 4 * (Real.pi / 2) = Real.pi + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi, mul_zero, Real.sin_zero]
  ring

theorem pair_excess_correction {b q : ℝ} (hb : b ^ 2 ≤ 1 / 10) (hq₀ : 0 ≤ q)
    (hq : q ≤ 2 / 5) (t : ℝ) :
    excessCost (pairWave 1 b) t 0 q ≤
      excessCost (pairWave 1 0) t 0 q + (Real.pi / 2 + 6 / 5) * b ^ 2 := by
  have hc : Continuous (fun x : ℝ => 2 * (b * Real.cos (2 * x)) ^ 2) :=
    continuous_const.mul ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow 2)
  have h := pairCross_integral hb hq₀ hq
  unfold pairCross at h
  rw [intervalIntegral.integral_sub
    (f := fun x => pairClip b q x - pairClip 0 q x)
    (g := fun x => 2 * (b * Real.cos (2 * x)) ^ 2)
    (((continuous_pairClip b q).sub (continuous_pairClip 0 q)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_sub
    ((continuous_pairClip b q).intervalIntegrable _ _)
    ((continuous_pairClip 0 q).intervalIntegrable _ _), pair_second_integral] at h
  rw [excess_pair_fold, excess_pair_fold]
  change q * (Real.pi * t) + (∫ x in (0 : ℝ)..(Real.pi / 2), pairClip b q x) ≤
    q * (Real.pi * t) + (∫ x in (0 : ℝ)..(Real.pi / 2), pairClip 0 q x) +
      (Real.pi / 2 + 6 / 5) * b ^ 2
  linarith only [h]

private theorem pair_large_first {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    excessCost (pairWave 1 0) t 0 (Real.cos (Real.pi * t / 2) ^ 2) ≤
      oddCosRecip t * (Real.pi / 2) := by
  have hw : halfSeries (fun _ => 1) 1 = pairWave 1 0 := by
    funext x
    simp [halfSeries, pairWave]
  have h := first_excess_exact (fun _ => 1) ht
  rw [hw] at h
  have he : excessCost (pairWave 1 0) t 0 (Real.cos (Real.pi * t / 2) ^ 2) =
      cosineFraction t * (Real.pi / 2) := by simpa [halfCost] using h
  rw [he]
  exact mul_le_mul_of_nonneg_right (cosineFraction_lt ht).le Real.pi_div_two_pos.le

private theorem pair_large_full (t b : ℝ) :
    excessCost (pairWave 1 b) t 0 0 = Real.pi / 2 * (1 + b ^ 2) := by
  let v : ℕ → ℝ := fun i => if i = 0 then 1 else b
  have hw : halfSeries v 2 = pairWave 1 b := by
    funext x
    rw [halfSeries, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [v, pairWave]
  rw [← hw, excess_zero, halfNormSq, Finset.sum_range_succ _ 1, Finset.sum_range_one]
  norm_num [v]

theorem pair_large {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : 3 / 5 ≤ t)
    (hF : 11 / 12 ≤ oddCosRecip t) (b : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ excessCost (pairWave 1 b) t 0 q ≤
      oddCosRecip t * (Real.pi / 2 * (1 + 2 * b ^ 2)) := by
  rcases le_total (b ^ 2) (1 / 10) with hb | hb
  · refine ⟨Real.cos (Real.pi * t / 2) ^ 2, sq_nonneg _, (pair_excess_correction hb (sq_nonneg _)
      (pair_large_level ht ht') t).trans ?_⟩
    have he : Real.pi / 2 + 6 / 5 ≤ oddCosRecip t * Real.pi := by
      linarith only [mul_le_mul_of_nonneg_right hF Real.pi_pos.le, Real.pi_gt_three]
    linarith only [pair_large_first ht, mul_le_mul_of_nonneg_right he (sq_nonneg b)]
  · refine ⟨0, le_rfl, ?_⟩
    rw [pair_large_full]
    have hu : 1 + b ^ 2 ≤ oddCosRecip t * (1 + 2 * b ^ 2) := by
      linarith only [hb, hF, mul_le_mul_of_nonneg_right hF (sq_nonneg b)]
    linarith only [mul_le_mul_of_nonneg_left hu Real.pi_div_two_pos.le]

end SteklovOdd
