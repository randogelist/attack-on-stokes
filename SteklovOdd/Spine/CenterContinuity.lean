import Spine.HalfMean
import Spine.HalfFull

/-! Continuity in the coefficients of a finite series with fixed weight.
The first moment is linear and the squared mass is a quadratic form. -/

namespace SteklovOdd

open MeasureTheory

private theorem center_cos_continuous (i : ℕ) :
    Continuous (fun x : ℝ => Real.cos (((i + 1 : ℕ) : ℝ) * x)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private theorem integral_halfSeries_of_integrable {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 Real.pi) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, g x * halfSeries v N x) =
      ∑ i ∈ Finset.range N, v i * cosMoment g i := by
  simp only [halfSeries, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
    (f := fun i x => g x * (v i * Real.cos (((i + 1 : ℕ) : ℝ) * x)))
    (fun i _ => hg.mul_continuousOn
      (continuous_const.mul (center_cos_continuous i)).continuousOn)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [cosMoment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  exact mul_left_comm _ _ _

private theorem continuous_half_linear {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 Real.pi) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ => ∫ x in (0 : ℝ)..Real.pi, g x * halfSeries v N x) := by
  simp only [integral_halfSeries_of_integrable hg]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem continuous_halfMean {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ => halfMean w (halfSeries v N) t) :=
  (continuous_half_linear hw.integrable N).div_const (Real.pi * t)

theorem continuous_halfMass {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ => halfMass w (halfSeries v N)) := by
  have he (v : ℕ → ℝ) : halfMass w (halfSeries v N) =
      ∑ i ∈ Finset.range N, v i * cosMoment (fun x => w x * halfSeries v N x) i := by
    have hi : IntervalIntegrable (fun x => w x * halfSeries v N x) volume 0 Real.pi :=
      hw.integrable.mul_continuousOn (continuous_halfSeries v N).continuousOn
    rw [← integral_halfSeries_of_integrable hi v N]
    simp only [halfMass, pow_two, mul_assoc]
  simp only [he]
  refine continuous_finsetSum _ ?_
  intro i _
  have hv : Continuous (fun v : ℕ → ℝ => v i) := continuous_apply i
  refine hv.mul ?_
  have hi : IntervalIntegrable (fun x => w x * Real.cos (((i + 1 : ℕ) : ℝ) * x))
      volume 0 Real.pi :=
    hw.integrable.mul_continuousOn (center_cos_continuous i).continuousOn
  have hc (v : ℕ → ℝ) : cosMoment (fun x => w x * halfSeries v N x) i =
      ∫ x in (0 : ℝ)..Real.pi, w x * Real.cos (((i + 1 : ℕ) : ℝ) * x) * halfSeries v N x := by
    unfold cosMoment
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_right_comm _ _ _
  simp only [hc]
  exact continuous_half_linear hi N

theorem continuous_halfCenter {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t) (N : ℕ) :
    Continuous (fun v : ℕ → ℝ =>
      halfMass w (fun x => halfSeries v N x - halfMean w (halfSeries v N) t)) := by
  have hm := continuous_halfMean hw N
  have he (v : ℕ → ℝ) := hw.center_formula (continuous_halfSeries v N)
    (halfMean w (halfSeries v N) t)
  simp only [he]
  exact ((continuous_halfMass hw N).sub
    ((continuous_const.mul hm).mul (continuous_half_linear hw.integrable N))).add
      ((hm.pow 2).mul continuous_const)

end SteklovOdd
