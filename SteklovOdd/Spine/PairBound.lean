import Spine.MixedTail
import Spine.OddTail

/-! The centered second harmonic varies by at most one on the first
half-arc for t ≤ 1/2. Its squared contribution fits the second-mode cost. -/

namespace SteklovOdd

theorem pairWave_bound {t a b : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : t ≤ 1 / 2)
    (hab : 4 * |b| ≤ |a|) :
    excessCost (pairWave a b) t (pairShift b t) (pairLevel a t) ≤
      oddCosRecip t * (Real.pi / 2 * (a ^ 2 + 2 * b ^ 2)) := by
  have h₁ : 2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (a * Real.cos x) ^ 2) ≤
      oddCosRecip t * (Real.pi / 2 * a ^ 2) := by
    simpa [oddWave, oddCost] using oddWave_tail (fun _ => a) 1 ht
  have hp := mul_pos Real.pi_pos ht.1
  have hu : Real.pi * t ≤ Real.pi / 2 := by
    linarith only [mul_le_mul_of_nonneg_left ht' Real.pi_pos.le]
  have hcos : 0 ≤ Real.cos (Real.pi * t) := Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hp.le, hu⟩
  have hc : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hf : Continuous (fun x => (a * Real.cos x) ^ 2) :=
    (continuous_const.mul Real.continuous_cos).pow 2
  have hg : Continuous (fun x => (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2) :=
    (continuous_const.mul (hc.sub continuous_const)).pow 2
  have h₂ : 2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2),
      (b * (Real.cos (2 * x) - Real.cos (Real.pi * t))) ^ 2) ≤
      oddCosRecip t * (Real.pi * b ^ 2) := by
    calc
      _ ≤ 2 * (∫ _x in (0 : ℝ)..(Real.pi * t / 2), b ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ zero_le_two
        refine intervalIntegral.integral_mono_on (half_pos hp).le
          (hg.intervalIntegrable _ _) intervalIntegrable_const ?_
        intro x hx
        have hl : 0 ≤ Real.cos (2 * x) - Real.cos (Real.pi * t) :=
          sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg zero_le_two hx.1)
            (by linarith only [hu, Real.pi_pos]) (by linarith only [hx.2]))
        have hh : Real.cos (2 * x) - Real.cos (Real.pi * t) ≤ 1 :=
          (sub_le_self _ hcos).trans (Real.cos_le_one _)
        simp only [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hl hh)
      _ = t * (Real.pi * b ^ 2) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lt_oddCosRecip ht).le
        (mul_nonneg Real.pi_pos.le (sq_nonneg _))
  rw [pairWave_excess ht hab, intervalIntegral.integral_add
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end SteklovOdd
