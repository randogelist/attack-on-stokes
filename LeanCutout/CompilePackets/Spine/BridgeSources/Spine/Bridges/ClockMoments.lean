import Spine.Bridges.M10_4
import Mathlib.MeasureTheory.Measure.Support

namespace AttackOnStokes.Bridges.ClockMoments

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

noncomputable def moment (w : ℝ → ℝ) (s T : ℝ) (n : ℕ) : ℝ := ∫ t in Ico s T, t ^ n * w t

theorem terminalTail {s T : ℝ} (hsT : s < T) {ρ : ℝ → ℝ} (hn : ∀ t, 0 ≤ ρ t)
    (loc : ∀ t ∈ Ico s T, IntervalIntegrable ρ volume s t)
    (hm : AEStronglyMeasurable ρ (volume.restrict (Ico s T)))
    (diverges : (∫⁻ t in Ico s T, ENNReal.ofReal (ρ t)) = ⊤)
    (b : ℝ) (hb : b ∈ Ico s T) :
    (∫ t in Ico b T, M10_4.clockDensity ρ s t) = M10_3.clock ρ s b := by
  let w := M10_4.clockDensity ρ s
  obtain ⟨hw,_,hdiv⟩ := M10_4.terminalClockMass hsT ρ hn loc hm
  have hb₁ : Ico s b ⊆ Ico s T := fun _ h => ⟨h.1,h.2.trans hb.2⟩
  have hb₂ : Ico b T ⊆ Ico s T := fun _ h => ⟨hb.1.trans h.1,h.2⟩
  have d : Disjoint (Ico s b) (Ico b T) := Set.disjoint_left.mpr fun _ h h' => (not_lt_of_ge h'.1 h.2)
  have add := setIntegral_union d measurableSet_Ico (hw.mono_set hb₁) (hw.mono_set hb₂)
  rw [Ico_union_Ico_eq_Ico hb.1 hb.2.le,hdiv.mpr diverges] at add
  have bal := M10_3.clock_unit_on_prefix ρ (loc b hb)
  change M10_3.clock ρ s b + (∫ x in s..b, w x) = 1 at bal
  rw [intervalIntegral.integral_of_le hb.1, ← integral_Ico_eq_integral_Ioc] at bal
  change 1 = (∫ t in Ico s b,w t) + ∫ t in Ico b T,w t at add
  change (∫ t in Ico b T,w t) = _
  linarith

theorem momentRoot {s T : ℝ} (hs : 0 ≤ s) (hT : s < T) {w : ℝ → ℝ} (hn : ∀ t, 0 ≤ w t)
    (hw : IntegrableOn w (Ico s T)) (total : (∫ t in Ico s T,w t) = 1)
    (tail : ∀ b ∈ Ioo s T, 0 < ∫ t in Ico b T, w t) :
    Tendsto (fun n : ℕ => moment w s T n ^ (n : ℝ)⁻¹) atTop (𝓝 T) := by
  have ht := hs.trans hT.le
  have powInt (n : ℕ) : IntegrableOn (fun t => t^n * w t) (Ico s T) := by
    apply (hw.const_mul (T^n)).mono' ((measurable_id.pow_const n).aestronglyMeasurable.mul hw.1)
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t tmem
    change ‖t^n * w t‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hs.trans tmem.1) _) (hn _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs.trans tmem.1) tmem.2.le _) (hn _)
  have upper (n : ℕ) : moment w s T n ≤ T^n := calc
    _ ≤ ∫ t in Ico s T, T^n * w t := by
      apply integral_mono_ae (powInt _) (hw.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht'
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs.trans ht'.1) ht'.2.le _) (hn _)
    _ = _ := by rw [integral_const_mul,total,mul_one]
  have low {b : ℝ} (hb : b ∈ Ioo s T) (n : ℕ) : b^n * (∫ t in Ico b T, w t) ≤ moment w s T n := by
    have sub : Ico b T ⊆ Ico s T := fun _ h => ⟨hb.1.le.trans h.1,h.2⟩
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ t in Ico b T, t^n * w t := by
        apply integral_mono_ae ((hw.mono_set sub).const_mul _) ((powInt n).mono_set sub)
        filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht'
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs.trans hb.1.le) ht'.1 _) (hn _)
      _ ≤ _ := by
        apply setIntegral_mono_set (powInt n) _ sub.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht'
        exact mul_nonneg (pow_nonneg (hs.trans ht'.1) _) (hn _)
  have root (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn' : 0 < n) : (x^n) ^ (n : ℝ)⁻¹ = x := by
    rw [← Real.rpow_natCast_mul hx, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn'.ne'),Real.rpow_one]
  have nm (n : ℕ) : 0 ≤ moment w s T n := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht'
    exact mul_nonneg (pow_nonneg (hs.trans ht'.1) _) (hn _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hbT⟩ := exists_between (max_lt ha hT)
    have hab := (le_max_left a s).trans_lt hb
    have hsb := (le_max_right a s).trans_lt hb
    let c := ∫ t in Ico b T, w t
    have hc : 0 < c := tail b ⟨hsb,hbT⟩
    have he : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have he' : Tendsto (fun n : ℕ => b * c ^ (n : ℝ)⁻¹) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).mul ((Real.continuousAt_const_rpow hc.ne').tendsto.comp he)
    filter_upwards [he'.eventually (lt_mem_nhds hab), eventually_gt_atTop (0 : ℕ)] with n hlau hn'
    apply hlau.trans_le
    have h := Real.rpow_le_rpow (mul_nonneg (pow_nonneg (hs.trans hsb.le) _) hc.le) (low ⟨hsb,hbT⟩ n) (inv_nonneg.mpr (Nat.cast_nonneg n))
    simpa only [Real.mul_rpow (pow_nonneg (hs.trans hsb.le) n) hc.le,root b (hs.trans hsb.le) n hn'] using h
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    apply lt_of_le_of_lt _ ha
    simpa only [root T ht n hn'] using Real.rpow_le_rpow (nm n) (upper n) (inv_nonneg.mpr (Nat.cast_nonneg n))

noncomputable def traceMeasure (s T : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ico s T)).withDensity (fun t => ENNReal.ofReal (w t))

theorem terminalSupport {s T : ℝ} (hT : s < T) {w : ℝ → ℝ} (hn : ∀ t, 0 ≤ w t)
    (hw : IntegrableOn w (Ico s T))
    (tail : ∀ b ∈ Ioo s T, 0 < ∫ t in Ico b T, w t) :
    IsGreatest (traceMeasure s T w).support T := by
  let μ := traceMeasure s T w
  constructor
  · apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨b,hb,hbT⟩ := exists_between (max_lt hl hT)
    have hsb := (le_max_right l s).trans_lt hb
    have hsub' : Ico b T ⊆ Ico s T := fun _ h => ⟨hsb.le.trans h.1,h.2⟩
    apply lt_of_lt_of_le _ (measure_mono (μ := μ) (show Ico b T ⊆ U from fun _ h =>
      hsub ⟨(le_max_left l s).trans_lt (hb.trans_le h.1),h.2.trans hr⟩))
    change 0 < (volume.restrict (Ico s T)).withDensity _ (Ico b T)
    rw [withDensity_apply _ measurableSet_Ico,Measure.restrict_restrict_of_subset hsub',
      ← ofReal_integral_eq_lintegral_ofReal (hw.mono_set hsub') (ae_of_all _ hn)]
    exact ENNReal.ofReal_pos.mpr (tail b ⟨hsb,hbT⟩)
  · intro x hx
    by_contra! h
    have hp := (Measure.mem_support_iff_forall _).mp hx (Ioi T) (Ioi_mem_nhds h)
    change 0 < (volume.restrict (Ico s T)).withDensity _ (Ioi T) at hp
    rw [withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi] at hp
    have d : Ioi T ∩ Ico s T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1.not_gt h.2.2
    simp [d] at hp

end AttackOnStokes.Bridges.ClockMoments
