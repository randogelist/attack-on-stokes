import Spine.ArcRotation

/-! Exact boundary measure of the symmetric competitor. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- In a period centered at zero, no translate with nonzero index can meet
the window when the length fraction is less than one. -/
theorem mem_arcWindow_centered {α x : ℝ} (ha : α < 1)
    (hx : x ∈ Set.Ioc (-Real.pi) Real.pi) :
    x ∈ arcWindow α ↔ x ∈ Set.Icc (-(Real.pi * α)) (Real.pi * α) := by
  have hr : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha Real.pi_pos
  constructor
  · rintro ⟨j, hj⟩
    have hzero : j = 0 := by
      by_contra hn
      rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with h | h
      · have hc : (j : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr h
        rw [Int.cast_neg, Int.cast_one] at hc
        have hmul := mul_le_mul_of_nonneg_left hc Real.two_pi_pos.le
        linarith only [hmul, hx.1, hr, (abs_le.mp hj).2]
      · have hc : ((1 : ℤ) : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr h
        rw [Int.cast_one] at hc
        have hmul := mul_le_mul_of_nonneg_left hc Real.two_pi_pos.le
        linarith only [hmul, hx.2, hr, (abs_le.mp hj).1]
    rw [hzero, Int.cast_zero, mul_zero, sub_zero] at hj
    exact abs_le.mp hj
  · intro h
    refine ⟨(0 : ℤ), ?_⟩
    rw [Int.cast_zero, mul_zero, sub_zero]
    exact abs_le.mpr h

theorem integral_arcWindowDensity {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..2 * Real.pi, arcWindowDensity α x) = 2 * Real.pi * α := by
  have hr : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hpos : 0 < Real.pi * α := mul_pos Real.pi_pos ha.1
  have hsub : Set.Icc (-(Real.pi * α)) (Real.pi * α) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun _ hx => ⟨(neg_lt_neg hr).trans_le hx.1, hx.2.trans hr.le⟩
  have he : Set.EqOn (arcWindowDensity α)
      ((Set.Icc (-(Real.pi * α)) (Real.pi * α)).indicator (fun _ => (1 : ℝ)))
      (Set.Ioc (-Real.pi) Real.pi) := by
    intro x hx
    have h := mem_arcWindow_centered ha.2 hx
    unfold arcWindowDensity
    by_cases hm : x ∈ arcWindow α
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (h.mp hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt h.mpr hm)]
  have ht := (arcWindowDensity_periodic α).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at ht
  have hpi : -Real.pi ≤ Real.pi := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  have hpa : -(Real.pi * α) ≤ Real.pi * α := (neg_nonpos.mpr hpos.le).trans hpos.le
  rw [ht, intervalIntegral.integral_of_le hpi,
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le hpa]
  ring

theorem integral_diskDensity_symArcs {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity (symArcs α m) x) = 2 * Real.pi * α := by
  have he : diskDensity (symArcs α 1) = arcWindowDensity α := by
    funext x
    simpa only [Nat.cast_one, one_mul] using diskDensity_symArcs_window α Nat.one_pos x
  have hi : ∀ a b, IntervalIntegrable (arcWindowDensity α) volume a b := by
    rw [← he]
    exact diskDensity_integrable (measurableSet_symArcs α 1)
  simp_rw [diskDensity_symArcs_window α hm]
  exact (integral_periodic_nat_dilate hm (arcWindowDensity_periodic α) hi).trans
    (integral_arcWindowDensity ha)

theorem volume_symArcs {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    volume (symArcs α m) = ENNReal.ofReal (2 * Real.pi * α) := by
  have hs : symArcs α m ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hfin : volume (symArcs α m) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono hs) ?_
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have he : (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity (symArcs α m) x) =
      (volume (symArcs α m)).toReal := by
    simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real] using
      diskDensity_mul_integral hs (measurableSet_symArcs α m) (fun _ => (1 : ℝ))
  exact (ENNReal.ofReal_toReal hfin).symm.trans
    (congrArg ENNReal.ofReal (he.symm.trans (integral_diskDensity_symArcs ha hm)))

end SteklovOdd
