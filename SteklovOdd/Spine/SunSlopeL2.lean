import Spine.SunArcSystem
import Spine.SunOddTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Reflection and taking a negative part preserve square integrability.
Only the values of the slope on the upper semicircle enter this argument. -/

namespace SteklovOdd

open Set Filter MeasureTheory

theorem sun_slope_L2 {d a τ k : ℝ} {u z : ℝ → ℝ}
    (he : SunArcEquations d a τ k u z) (hπ : a ≤ Real.pi)
    (hs : MemLp z 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))) :
    MemLp (sunOddTest d a (sunNeg (sunSlopeDiff d z))) 2
      (volume.restrict (sunOddDomain d a)) := by
  let S := Ioo (0 : ℝ) Real.pi
  have hz : MemLp (S.indicator z) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hs
  have hr := hz.comp_measurePreserving
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) (Real.pi+d))
  have hq : MemLp (sunSlopeDiff d z) 2 (volume.restrict (Ioo d a)) := by
    refine ((hz.sub hr).restrict (Ioo d a)).ae_eq ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx
    have hxS : x ∈ S := ⟨he.order.trans_lt hx.1, hx.2.trans_le hπ⟩
    have hR : sunR d x ∈ S := by
      unfold sunR
      exact ⟨by linarith only [hx.2, hπ, he.order], by linarith only [hx.1]⟩
    change S.indicator z x - S.indicator z (sunR d x) = z x - z (sunR d x)
    rw [indicator_of_mem hxS, indicator_of_mem hR]
  let W := (Ioo d a).indicator (sunNeg (sunSlopeDiff d z))
  have hw : MemLp W 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hq.neg_part
  have hn : MemLp (fun x => W (-x)) 2 volume := by
    have hh := hw.comp_measurePreserving
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0)
    simpa only [Function.comp_def, zero_sub] using hh
  exact (hw.sub hn).restrict (sunOddDomain d a)

#print axioms sun_slope_L2

end SteklovOdd
