import GGHResidualPhysical.Spine.Balances

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} {a : S} {n : ℕ} {t s : ℝ}
  {i j : Option (ℝ → Z)} {v w : Trace H}

namespace Forms
variable (F : Forms X)

theorem compare_data {a' : S} (hv : X.Lift a n t i v) (hw : X.Lift a' n s j w) (hst : s ≤ t)
    {r : Option (ℝ → Z)}
    (he : ∀ x, ‖windowForce n j x - windowForce n i x‖ ^ 2 = ‖windowForce n r x‖ ^ 2)
    {b : ℝ} (hb : b ∈ Icc 0 s) (hs : ∀ x ∈ Icc 0 b, v.gap w x ≤ 1) :
    v.gap w b ≤ (v.gap w 0 + F.C * (∫ x in (0:ℝ)..horizon n, ‖windowForce n r x‖ ^ 2)) *
      Real.exp (F.C * (t + v.energy)) := by
  let f (x : ℝ) := F.C * (1 + v.Y x)
  let g (x : ℝ) := ‖windowForce n r x‖ ^ 2
  have hf : Continuous f := continuous_const.mul (continuous_const.add v.contY)
  have hn (x : ℝ) : 0 ≤ f x := mul_nonneg F.Cpos.le (add_nonneg zero_le_one (sq_nonneg _))
  have hg : IntervalIntegrable g volume 0 (horizon n) := force_sq_int n r
  have hu := F.diff s t v w hv.2.2.1.2 hw.2.2.1.2 hst
  have hineq (x : ℝ) (hx : x ∈ Icc 0 b) :
      v.gap w x ≤ v.gap w 0 + F.C * (∫ y in (0:ℝ)..horizon n, g y) +
          ∫ y in (0:ℝ)..x, f y * v.gap w y := by
    have hxs := hx.2.trans hb.2
    have hxt := hxs.trans hst
    have hxn := hxt.trans hv.2.1
    have hgi : IntervalIntegrable g volume 0 x := hg.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le (horizon_pos n).le]
      exact Icc_subset_Icc le_rfl hxn)
    have hfi : IntervalIntegrable (fun y => f y * v.gap w y) volume 0 x :=
      (hf.mul (v.contGap w)).intervalIntegrable _ _
    have hle := hu.le (show x ∈ Icc 0 s from ⟨hx.1, hxs⟩) ((hgi.const_mul F.C).add hfi)
    have hi : v.gap w x ≤ v.gap w 0 + ∫ y in (0:ℝ)..x, F.C * g y + f y * v.gap w y := by
      apply hle
      have hm (d : ℝ) (hd : x ≤ d) : volume.restrict (Ioc 0 x) ≤ volume.restrict (Ioc 0 d) :=
        Measure.restrict_mono (Ioc_subset_Ioc le_rfl hd) le_rfl
      filter_upwards [ae_mono (hm t hxt) hv.2.2.2.2, ae_mono (hm s hxs) hw.2.2.2.2,
        ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hvy hwy hy
      have hpt := F.point_diff (u := X.chart.high v y) (z := X.chart.high w y)
        (p := v.u y) (q := w.u y) hvy.1 hwy.1 hvy.2 hwy.2
        (hs y ⟨hy.1.le, hy.2.trans hx.2⟩)
      change _ ≤ F.C * ‖windowForce n j y - windowForce n i y‖ ^ 2 + f y * v.gap w y at hpt
      rw [he y] at hpt
      exact hpt
    rw [intervalIntegral.integral_add (hgi.const_mul F.C) hfi,
      intervalIntegral.integral_const_mul, ← add_assoc] at hi
    have hgm := intervalIntegral.integral_mono_interval le_rfl hx.1 hxn
      (Eventually.of_forall (fun y => show 0 ≤ g y from sq_nonneg _)) hg
    exact hi.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgm F.Cpos.le)) le_rfl)
  have hle := integral_gronwall hf (v.contGap w) hn hb.1 hineq
  have hm := prefix_mono hf hn hb.1 (hb.2.trans hst)
  have ht : (∫ x in (0:ℝ)..t, f x) = F.C * (t + v.energy) := by
    have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t :=
      intervalIntegrable_const
    have hy : IntervalIntegrable v.Y volume 0 t := v.contY.intervalIntegrable _ _
    unfold f Trace.energy
    rw [hv.tag, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hone hy,
      intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one]
  exact hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hm.trans_eq ht))
    (add_nonneg (sq_nonneg _) (mul_nonneg F.Cpos.le (intervalIntegral.integral_nonneg (horizon_pos n).le
      (fun _ _ => sq_nonneg _)))))

theorem comparison (hv : X.Lift a n t i v) (hw : X.Lift a n s j w) (hst : s ≤ t)
    {r : Option (ℝ → Z)}
    (he : ∀ x, ‖windowForce n j x - windowForce n i x‖ ^ 2 = ‖windowForce n r x‖ ^ 2)
    {b : ℝ} (hb : b ∈ Icc 0 s) (hs : ∀ x ∈ Icc 0 b, v.gap w x ≤ 1) :
    v.gap w b ≤ boundQ F.C t v.energy (∫ x in (0:ℝ)..horizon n, ‖windowForce n r x‖ ^ 2) := by
  have h := F.compare_data hv hw hst he hb hs
  have hz : v.gap w 0 = 0 := by simp [Trace.gap, hw.initial, hv.initial]
  rw [hz, zero_add] at h
  exact h

include F in
theorem unique (hv : X.Lift a n t i v) (hw : X.Lift a n t i w) : w = v := by
  have he (x : ℝ) : ‖windowForce n i x - windowForce n i x‖ ^ 2 =
      ‖windowForce n (none : Option (ℝ → Z)) x‖ ^ 2 := by rw [sub_self]; rfl
  have zero_gap (b : ℝ) (hb : b ∈ Icc 0 t) (hs : ∀ x ∈ Icc 0 b, v.gap w x ≤ 1) :
      v.gap w b ≤ 0 := by
    have hz := F.comparison hv hw le_rfl he hb hs
    simpa [boundQ, windowForce, clean, prescribed] using hz
  have hall : ∀ x ∈ Icc 0 t, v.gap w x ≤ 1 := by
    by_contra hn
    obtain ⟨b, hb, h1, hs⟩ := first_contact (v.contGap w)
      (by simp [Trace.gap, hw.initial, hv.initial]) hv.1 hn
    have hh := zero_gap b (Ioc_subset_Icc_self hb) hs
    rw [h1] at hh
    exact zero_lt_one.not_ge hh
  apply Trace.ext_window (hw.tag.trans hv.tag.symm)
  rw [hw.tag]
  intro x hx
  have h := zero_gap x hx (fun y hy => hall y ⟨hy.1, hy.2.trans hx.2⟩)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  unfold Trace.gap at h
  nlinarith only [h]

theorem gronwall (hv : X.Lift a n t i v) {r : ℝ → Z} (h : Switch r i j)
    (hw : X.Stop a n t j v w) : v.err w ≤ boundQ F.C t v.energy (mass n r) := by
  obtain ⟨_, _, htag, hb, hw', hs, _⟩ := hw
  have he (x : ℝ) : ‖windowForce n j x - windowForce n i x‖ ^ 2 = ‖windowForce n (some r) x‖ ^ 2 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change ‖windowForce n (some r) x - 0‖ ^ 2 = _
      rw [sub_zero]
    · change ‖0 - windowForce n (some r) x‖ ^ 2 = _
      rw [zero_sub, norm_neg]
  apply Trace.top_le (le_min v.pos.le w.pos.le)
  intro x hx
  have hl := hx.2.trans (min_le_right _ _)
  exact F.comparison hv hw' hb he ⟨hx.1, hl⟩ (fun z hz => hs z ⟨hz.1, hz.2.trans hl⟩)

end Forms
end Scale
end GGHResidualPhysical
end
