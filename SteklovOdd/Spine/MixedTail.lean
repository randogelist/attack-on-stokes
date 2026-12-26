import Spine.HalfExcess
import Spine.CosineBound

/-! Center a mixture of the first two cosines at the two cutoff points.
The reflected tails have the same threshold and opposite cross terms. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def pairWave (a b x : ℝ) : ℝ :=
  a * Real.cos x + b * Real.cos (2 * x)

noncomputable def pairShift (b t : ℝ) : ℝ :=
  b * Real.cos (Real.pi * t)

noncomputable def pairLevel (a t : ℝ) : ℝ :=
  (a * Real.cos (Real.pi * t / 2)) ^ 2

private theorem pair_factor_nonneg {a b z c : ℝ} (hab : 4 * |b| ≤ |a|)
    (hz : |z| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ (a + 2 * b * z) ^ 2 - (2 * b * c) ^ 2 := by
  have h (u : ℝ) (hu : |u| ≤ 1) : |2 * b * u| ≤ 2 * |b| := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_of_le_one_right (mul_nonneg zero_le_two (abs_nonneg _)) hu
  have ha : |a| ≤ |a + 2 * b * z| + |2 * b * z| := by
    have he := abs_add_le (a + 2 * b * z) (-(2 * b * z))
    rwa [show a + 2 * b * z + -(2 * b * z) = a by ring, abs_neg] at he
  have hu : |2 * b * c| ≤ |a + 2 * b * z| := by linarith only [ha, hab, h z hz, h c hc]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs, sq_abs] at hs
  exact sub_nonneg.mpr hs

private theorem pair_tail_sign {a b : ℝ} (hab : 4 * |b| ≤ |a|) (t x : ℝ) :
    (Real.cos (Real.pi * t / 2) ^ 2 ≤ Real.cos x ^ 2 →
      0 ≤ (pairWave a b x - pairShift b t) ^ 2 - pairLevel a t) ∧
    (Real.cos x ^ 2 ≤ Real.cos (Real.pi * t / 2) ^ 2 →
      (pairWave a b x - pairShift b t) ^ 2 - pairLevel a t ≤ 0) := by
  have he : (pairWave a b x - pairShift b t) ^ 2 - pairLevel a t =
      (Real.cos x ^ 2 - Real.cos (Real.pi * t / 2) ^ 2) *
        ((a + 2 * b * Real.cos x) ^ 2 - (2 * b * Real.cos (Real.pi * t / 2)) ^ 2) := by
    have hd := Real.cos_two_mul (Real.pi * t / 2)
    rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at hd
    rw [pairWave, pairShift, pairLevel, hd, Real.cos_two_mul]
    ring
  have hp := pair_factor_nonneg hab (Real.abs_cos_le_one x)
    (Real.abs_cos_le_one (Real.pi * t / 2))
  rw [he]
  exact ⟨fun h => mul_nonneg (sub_nonneg.mpr h) hp,
    fun h => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp⟩

private theorem pair_cos_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ Real.pi / 2)
    (hxy : x ≤ y) : Real.cos y ^ 2 ≤ Real.cos x ^ 2 := by
  have hn := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans (hx.trans hxy), hy⟩
  exact pow_le_pow_left₀ hn (Real.cos_le_cos_of_nonneg_of_le_pi hx
    (by linarith only [hy, Real.pi_pos]) hxy) 2

theorem pairWave_excess {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hab : 4 * |b| ≤ |a|) :
    excessCost (pairWave a b) t (pairShift b t) (pairLevel a t) =
      2 * ∫ x in (0 : ℝ)..(Real.pi * t / 2),
        ((a * Real.cos x) ^ 2 + (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2) := by
  let r := Real.pi * t / 2
  let q := pairLevel a t
  let g (x : ℝ) := max ((pairWave a b x - pairShift b t) ^ 2 - q) 0
  let F (x : ℝ) := g x + g (Real.pi - x)
  let P (x : ℝ) := (a * Real.cos x) ^ 2 + (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2
  have hr : 0 ≤ r := (half_pos (mul_pos Real.pi_pos ht.1)).le
  have hu : r ≤ Real.pi / 2 := by
    unfold r
    linarith only [mul_lt_mul_of_pos_left ht.2 Real.pi_pos]
  have hc : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hw : Continuous (pairWave a b) :=
    (continuous_const.mul Real.continuous_cos).add (continuous_const.mul hc)
  have hg : Continuous g := (((hw.sub continuous_const).pow 2).sub continuous_const).max
    continuous_const
  have hgr : Continuous (fun x => g (Real.pi - x)) :=
    hg.comp (continuous_const.sub continuous_id)
  have hF : Continuous F := hg.add hgr
  have hP : Continuous P := ((continuous_const.mul Real.continuous_cos).pow 2).add
    ((continuous_const.mul (hc.sub continuous_const)).pow 2)
  have hfold : (∫ x in (0 : ℝ)..Real.pi, g x) = ∫ x in (0 : ℝ)..Real.pi / 2, F x := by
    unfold F
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hgr.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left g, sub_zero,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hzero : (∫ x in r..Real.pi / 2, F x) = 0 := by
    calc
      _ = ∫ _x in r..Real.pi / 2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hu] at hx
        have h := pair_cos_sq_le hr hx.2 hx.1
        have h' := (pair_tail_sign hab t (Real.pi - x)).2
        rw [Real.cos_pi_sub, neg_sq] at h'
        unfold F g q
        rw [max_eq_right ((pair_tail_sign hab t x).2 h), max_eq_right (h' h), add_zero]
      _ = 0 := by simp
  have htail : (∫ x in (0 : ℝ)..r, F x) =
      2 * ((∫ x in (0 : ℝ)..r, P x) - r * q) := by
    calc
      _ = ∫ x in (0 : ℝ)..r, 2 * (P x - q) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hr] at hx
        have h := pair_cos_sq_le hx.1 hu hx.2
        have h' := (pair_tail_sign hab t (Real.pi - x)).1
        rw [Real.cos_pi_sub, neg_sq] at h'
        unfold F g q
        rw [max_eq_left ((pair_tail_sign hab t x).1 h), max_eq_left (h' h)]
        have he : Real.cos (2 * (Real.pi - x)) = Real.cos (2 * x) := by
          rw [Real.cos_two_mul, Real.cos_pi_sub, neg_sq, Real.cos_two_mul]
        unfold pairWave pairShift P
        rw [Real.cos_pi_sub, he]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (hP.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change q * (Real.pi * t) + (∫ x in (0 : ℝ)..Real.pi, g x) = 2 * ∫ x in (0 : ℝ)..r, P x
  rw [hfold, ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable _ r) (hF.intervalIntegrable r _), hzero, add_zero, htail,
    show Real.pi * t = 2 * r by unfold r; ring]
  ring

end SteklovOdd
