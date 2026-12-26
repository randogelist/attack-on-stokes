import Spine.SunOddTest

namespace SteklovOdd

open Set Filter MeasureTheory

theorem sun_odd_L1 {d a : ℝ} {w : ℝ → ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hw : ∀ x, 0 ≤ w x) (hi : SunOddIntegrable d a w) :
    IntegrableOn (sunOddTest d a w) (sunOddDomain d a) := by
  let W := sunOddTest d a w
  have hs : IntegrableOn (fun x => W x ^ 2) (Ioo d a) :=
    hi.square.mono_set subset_union_left
  have hpos : ∀ᵐ x ∂volume.restrict (Ioo d a), 0 ≤ W x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx
    dsimp only [W]
    rw [sunOddTest_pos hd hx]
    exact hw x
  have hm : AEStronglyMeasurable W (volume.restrict (Ioo d a)) := by
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable hs.aestronglyMeasurable).congr ?_
    filter_upwards [hpos] with x hx using Real.sqrt_sq hx
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo d a) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : IntegrableOn W (Ioo d a) := by
    refine Integrable.mono' (hs.add hc) hm ?_
    filter_upwards [hpos] with x hx
    change ‖W x‖ ≤ W x ^ 2 + 1
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith only [sq_nonneg (W x - 1), sq_nonneg (W x)]
  have hn := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr hp).symm.comp_sub_left 0
  have hr : IntervalIntegrable (fun x => -W x) volume (-a) (-d) := by
    simpa only [zero_sub, W, sunOddTest_neg] using hn
  have hneg : IntegrableOn W (Ioo (-a) (-d)) := by
    have hu := (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_neg ha)).mp hr
    refine Integrable.congr (Integrable.neg hu) ?_
    exact Eventually.of_forall fun x => neg_neg (W x)
  exact hp.union hneg

#print axioms sun_odd_L1

end SteklovOdd
