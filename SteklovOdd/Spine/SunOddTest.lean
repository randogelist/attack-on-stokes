import Spine.SunGap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The odd extension on two reflected arcs converts the logarithmic
energy into twice the positive-arc quadratic form. Both the energy
and the squared norm acquire the same factor. -/

namespace SteklovOdd

open Set Filter MeasureTheory

noncomputable def sunK (t : ℝ) : ℝ := -Real.log (2 * |Real.sin (t/2)|)

theorem sunK_neg (t : ℝ) : sunK (-t) = sunK t := by
  unfold sunK
  rw [neg_div, Real.sin_neg, abs_neg]

theorem sunK_sub_add {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) Real.pi)
    (hy : y ∈ Ioo (0 : ℝ) Real.pi) (hne : x ≠ y) :
    sunK (x-y) - sunK (x+y) = sunD x y := by
  obtain ⟨hx₀, hxπ⟩ := hx
  obtain ⟨hy₀, hyπ⟩ := hy
  have hp : 0 < Real.sin ((x+y)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hn : 0 < |Real.sin ((x-y)/2)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show (x-y)/2 = -((y-x)/2) by ring, Real.sin_neg, abs_neg]
      exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  unfold sunK sunD
  rw [abs_of_pos hp, Real.log_mul two_ne_zero hn.ne', Real.log_mul two_ne_zero hp.ne',
    Real.log_div hp.ne' hn.ne']
  ring

def sunOddDomain (d a : ℝ) := Ioo d a ∪ Ioo (-a) (-d)

noncomputable def sunOddTest (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Ioo d a).indicator w x - (Ioo d a).indicator w (-x)

theorem sunOddTest_neg (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    sunOddTest d a w (-x) = -sunOddTest d a w x := by
  unfold sunOddTest
  rw [neg_neg, neg_sub]

theorem sunOddTest_pos {d a x : ℝ} (hd : 0 ≤ d) (hx : x ∈ Ioo d a) (w : ℝ → ℝ) :
    sunOddTest d a w x = w x := by
  have hn : -x ∉ Ioo d a := fun h => by linarith only [hd, hx.1, h.1]
  rw [sunOddTest, indicator_of_mem hx, indicator_of_notMem hn, sub_zero]

theorem sunOddTest_zero {d a x : ℝ} (hx : x ∉ sunOddDomain d a) (w : ℝ → ℝ) :
    sunOddTest d a w x = 0 := by
  have h₁ : x ∉ Ioo d a := fun h => hx (Or.inl h)
  have h₂ : -x ∉ Ioo d a := fun h =>
    hx (Or.inr ⟨by linarith only [h.2], by linarith only [h.1]⟩)
  rw [sunOddTest, indicator_of_notMem h₁, indicator_of_notMem h₂, sub_zero]

private theorem sunOdd_split {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    {f : ℝ → ℝ} (hf : IntegrableOn f (sunOddDomain d a)) :
    (∫ x in sunOddDomain d a, f x) = ∫ x, f x + f (-x) ∂sunGapMeasure d a := by
  have h₁ : IntegrableOn f (Ioo d a) := hf.mono_set subset_union_left
  have h₂ : IntegrableOn f (Ioo (-a) (-d)) := hf.mono_set subset_union_right
  have hdis : Disjoint (Ioo d a) (Ioo (-a) (-d)) :=
    Set.disjoint_left.mpr fun _ hx hy => by linarith only [hd, hx.1, hy.2]
  have hi : IntervalIntegrable f volume (-a) (-d) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_le_neg ha)).mpr h₂
  have hs : IntervalIntegrable (fun x => f (-x)) volume d a := by
    simpa only [zero_sub, neg_neg] using hi.symm.comp_sub_left 0
  have h₃ := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hs
  unfold sunOddDomain sunGapMeasure
  rw [setIntegral_union hdis measurableSet_Ioo h₁ h₂, integral_add h₁ h₃]
  have he := intervalIntegral.integral_comp_neg (a := d) (b := a) f
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (neg_le_neg ha),
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc] at he
  exact congrArg ((∫ x in Ioo d a, f x) + ·) he.symm

theorem sunOddTest_mean {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a) {w : ℝ → ℝ}
    (hi : IntegrableOn (sunOddTest d a w) (sunOddDomain d a)) :
    (∫ x in sunOddDomain d a, sunOddTest d a w x) = 0 := by
  rw [sunOdd_split hd ha hi]
  simp only [sunOddTest_neg, add_neg_cancel, integral_zero]

theorem sunOddTest_square {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a) {w : ℝ → ℝ}
    (hi : IntegrableOn (fun x => sunOddTest d a w x ^ 2) (sunOddDomain d a)) :
    (∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2) =
      2 * ∫ x, w x ^ 2 ∂sunGapMeasure d a := by
  rw [sunOdd_split hd ha hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
    with x hx
  rw [sunOddTest_neg, sunOddTest_pos hd hx]
  ring

noncomputable def sunOddPotential (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in sunOddDomain d a, sunK (x-y) * sunOddTest d a w y

def SunOddRow (d a : ℝ) (w : ℝ → ℝ) (x : ℝ) : Prop :=
  IntegrableOn (fun y => sunK (x-y) * sunOddTest d a w y) (sunOddDomain d a)

theorem sunOddPotential_pair {d a x : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a ≤ Real.pi) (hx : x ∈ Ioo d a) {w : ℝ → ℝ}
    (hp : SunOddRow d a w x) (hn : SunOddRow d a w (-x)) :
    sunOddPotential d a w x = (∫ y, sunD x y * w y ∂sunGapMeasure d a) ∧
    sunOddPotential d a w (-x) = -(∫ y, sunD x y * w y ∂sunGapMeasure d a) := by
  have hx' : x ∈ Ioo (0 : ℝ) Real.pi := ⟨hd.trans_lt hx.1, hx.2.trans_le hπ⟩
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y :=
    (Measure.ae_ne volume x).mono fun _ hy => Ne.symm hy
  unfold sunOddPotential
  unfold SunOddRow at hp hn
  rw [sunOdd_split hd ha hp, sunOdd_split hd ha hn, ← integral_neg]
  constructor
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
      ae_restrict_of_ae hne] with y hy hxy
    have hy' : y ∈ Ioo (0 : ℝ) Real.pi := ⟨hd.trans_lt hy.1, hy.2.trans_le hπ⟩
    rw [sunOddTest_neg, sunOddTest_pos hd hy, sub_neg_eq_add, ← sunK_sub_add hx' hy' hxy]
    ring
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a)),
      ae_restrict_of_ae hne] with y hy hxy
    have hy' : y ∈ Ioo (0 : ℝ) Real.pi := ⟨hd.trans_lt hy.1, hy.2.trans_le hπ⟩
    rw [sunOddTest_neg, sunOddTest_pos hd hy, show -x-y = -(x+y) by ring,
      show -x - -y = -(x-y) by ring, sunK_neg, sunK_neg, ← sunK_sub_add hx' hy' hxy]
    ring

structure SunOddIntegrable (d a : ℝ) (w : ℝ → ℝ) : Prop where
  rows : ∀ᵐ x ∂sunGapMeasure d a, SunOddRow d a w x ∧ SunOddRow d a w (-x)
  square : IntegrableOn (fun x => sunOddTest d a w x ^ 2) (sunOddDomain d a)
  quad : IntegrableOn (fun x => sunOddTest d a w x * sunOddPotential d a w x)
    (sunOddDomain d a)

theorem sunOddTest_quadratic {d a : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a ≤ Real.pi) {w : ℝ → ℝ} (hi : SunOddIntegrable d a w) :
    (∫ x in sunOddDomain d a, sunOddTest d a w x * sunOddPotential d a w x) =
      2 * ∫ x, w x * (∫ y, sunD x y * w y ∂sunGapMeasure d a) ∂sunGapMeasure d a := by
  rw [sunOdd_split hd ha hi.quad, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.rows, ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := d) (b := a))] with x hrow hx
  obtain ⟨hp, hn⟩ := sunOddPotential_pair hd ha hπ hx hrow.1 hrow.2
  rw [sunOddTest_neg, sunOddTest_pos hd hx, hp, hn]
  ring

def SunOddBound (d a : ℝ) (w : ℝ → ℝ) (k : ℝ) : Prop :=
  (∫ x in sunOddDomain d a, sunOddTest d a w x * sunOddPotential d a w x) ≤
    k * ∫ x in sunOddDomain d a, sunOddTest d a w x ^ 2

theorem sun_dual_of_odd_test {d a k : ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hπ : a ≤ Real.pi) {w : ℝ → ℝ} (hi : SunOddIntegrable d a w)
    (hb : SunOddBound d a w k) :
    (∫ x, w x * (∫ y, sunD x y * w y ∂sunGapMeasure d a) ∂sunGapMeasure d a) ≤
      k * ∫ x, w x ^ 2 ∂sunGapMeasure d a := by
  unfold SunOddBound at hb
  rw [sunOddTest_quadratic hd ha hπ hi, sunOddTest_square hd ha hi.square,
    mul_left_comm k] at hb
  exact le_of_mul_le_mul_left hb zero_lt_two

#print axioms sunOddTest_mean
#print axioms sunOddTest_quadratic
#print axioms sun_dual_of_odd_test

end SteklovOdd
