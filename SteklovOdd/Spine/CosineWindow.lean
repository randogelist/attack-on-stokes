import Spine.SymVolume
import Spine.ProfileBounds

/-! A half-turn periodic integrand has equal contributions from the two
arcs. The centered window includes both endpoints. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem two_arc_window_integral {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f Real.pi) :
    (∫ x in symArcs α 2, f x) =
      2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), f x) := by
  let g (y : ℝ) := arcWindowDensity α y * f (y / 2)
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro y
    unfold g
    rw [arcWindowDensity_periodic α y,
      show (y + 2 * Real.pi) / 2 = y / 2 + Real.pi by ring, hp (y / 2)]
  have hi : ∀ a b, IntervalIntegrable g volume a b := by
    have he : diskDensity (symArcs α 1) = arcWindowDensity α := by
      funext y
      simpa only [Nat.cast_one, one_mul] using diskDensity_symArcs_window α Nat.one_pos y
    unfold g
    rw [← he]
    exact diskDensity_mul_integrable (g := fun y => f (y / 2)) (measurableSet_symArcs α 1)
      (hc.comp (continuous_id.div_const 2))
  have hd : (∫ x in symArcs α 2, f x) = ∫ y in (0 : ℝ)..2 * Real.pi, g y := by
    have hs : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
    have htwo : 0 < (2 : ℕ) := Nat.succ_pos 1
    rw [← diskDensity_mul_integral hs (measurableSet_symArcs α 2) f,
      ← integral_periodic_nat_dilate htwo hg hi]
    apply congrArg (fun h : ℝ → ℝ => ∫ x in (0 : ℝ)..2 * Real.pi, h x)
    funext x
    unfold g
    rw [diskDensity_symArcs_window α htwo, Nat.cast_ofNat,
      show 2 * x / 2 = x by ring]
  have hr : Real.pi * α < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  have hpos : 0 < Real.pi * α := mul_pos Real.pi_pos ha.1
  have hsub : Set.Icc (-(Real.pi * α)) (Real.pi * α) ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun _ hx => ⟨(neg_lt_neg hr).trans_le hx.1, hx.2.trans hr.le⟩
  have he : Set.EqOn g
      ((Set.Icc (-(Real.pi * α)) (Real.pi * α)).indicator (fun y => f (y / 2)))
      (Set.Ioc (-Real.pi) Real.pi) := by
    intro y hy
    have h := mem_arcWindow_centered ha.2 hy
    unfold g arcWindowDensity
    by_cases hm : y ∈ arcWindow α
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (h.mp hm), one_mul]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt h.mpr hm), zero_mul]
  have ht := hg.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at ht
  have hpi : -Real.pi ≤ Real.pi := (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le
  have hpa : -(Real.pi * α) ≤ Real.pi * α := (neg_nonpos.mpr hpos.le).trans hpos.le
  rw [hd, ht, intervalIntegral.integral_of_le hpi,
    setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_self_of_subset_right hsub, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hpa, intervalIntegral.integral_comp_div f two_ne_zero,
    neg_div, smul_eq_mul]

theorem cosine_window_mass {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bdryL2 (symArcs α 2) (baseMode 1 (Finsupp.single 0 1)) =
      2 * (∫ x in -(Real.pi * α / 2)..(Real.pi * α / 2), (Real.cos x) ^ 2) := by
  have he (x : ℝ) : trigEval (baseMode 1 (Finsupp.single 0 1)) x = Real.cos x := by
    simp [eval_baseMode, modeFreq]
  unfold bdryL2
  simp only [he]
  refine two_arc_window_integral (f := fun x => (Real.cos x) ^ 2) ha
    ((continuous_pow 2).comp Real.continuous_cos) ?_
  intro x
  simp only [Real.cos_add_pi, neg_sq]

end SteklovOdd
