import Spine.SunRigidity
import Spine.SunReflection
import Spine.IntervalWeights
import Spine.IntervalTrace

/-! Reflection forces an optimal pair of arcs onto one of two axes.
The vertical alternative has the smaller interval constant. -/

namespace SteklovOdd

open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem reflectedSector_sine_zero {Γ : Set ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ) (a b : ℝ) :
    (∫ x in reflectedSector Γ a b, Real.sin (2*x)) = 0 := by
  let D := reflectedSector Γ a b
  let g (x : ℝ) := diskDensity D x * Real.sin (2*x)
  have he (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) Real.pi) :
      diskDensity D (2 * Real.pi - x) = diskDensity D x := by
    have hu : 2 * Real.pi - x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨by linarith only [hx.2, Real.pi_pos], sub_lt_self _ hx.1⟩
    have hv : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩
    have hmem : 2 * Real.pi - x ∈ D ↔ x ∈ D := by
      change (2 * Real.pi - x ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
        toIcoMod Real.two_pi_pos 0 (a + (b-a)/Real.pi *
          min (2 * Real.pi - x) (2 * Real.pi - (2 * Real.pi - x))) ∈ Γ) ↔
        (x ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
        toIcoMod Real.two_pi_pos 0 (a + (b-a)/Real.pi * min x (2 * Real.pi - x)) ∈ Γ)
      rw [sub_sub_cancel, min_comm (2 * Real.pi - x), and_iff_right hu, and_iff_right hv]
    rw [diskDensity_eqOn D hu, diskDensity_eqOn D hv]
    by_cases h : x ∈ D
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]
  have hg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) Real.pi) :
      g (2 * Real.pi - x) = -g x := by
    have hsin : Real.sin (2 * (2 * Real.pi - x)) = -Real.sin (2*x) := by
      rw [show 2 * (2 * Real.pi - x) = (2 * Real.pi - 2*x) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi,
        zero_mul, one_mul, zero_sub]
    unfold g
    rw [hsin]
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simp
    · rw [he x ⟨h, hx.2⟩, mul_neg]
  have hright : (∫ x in Real.pi..2 * Real.pi, g x) = -(∫ x in (0 : ℝ)..Real.pi, g x) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) g (2 * Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at h
    rw [← h, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact hg x hx
  have hd : MeasurableSet D := reflectedSector_measurable hs hm a b
  have hi : ∀ u v, IntervalIntegrable g volume u v := diskDensity_mul_integrable hd
    (g := fun x => Real.sin (2*x)) (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [← diskDensity_mul_integral (reflectedSector_sub Γ a b) hd (fun x => Real.sin (2*x))]
  change (∫ x in (0 : ℝ)..2 * Real.pi, g x) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _),
    hright, add_neg_cancel]

private theorem phase_moment_upper {E : Set ℝ} {t : ℝ}
    (hs : E ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2 * Real.pi * t))
    (ht : t ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    (∫ x in E, Real.cos (2*(x-β))) ≤ 2 * Real.sin (Real.pi*t) := by
  let D := Ico (0 : ℝ) (2 * Real.pi)
  let f := phaseScore t 2 β
  have hc : Continuous (fun x : ℝ => Real.cos (2*(x-β))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hf : Continuous f := by
    unfold f phaseScore
    rw [Nat.cast_ofNat]
    exact hc.sub continuous_const
  have hi : IntegrableOn (E.indicator f) D volume :=
    (show IntegrableOn f D volume from
      hf.integrableOn_Icc.mono_set Ico_subset_Icc_self).indicator hm
  have hj : IntegrableOn (fun x => max (f x) 0) D volume :=
    (hf.max continuous_const).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have h : (∫ x in D, E.indicator f x) ≤ ∫ x in D, max (f x) 0 := by
    apply integral_mono hi hj
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact le_max_left _ _
    · rw [indicator_of_notMem hx]
      exact le_max_right _ _
  rw [setIntegral_indicator hm, inter_eq_self_of_subset_right hs] at h
  unfold D f at h
  rw [integral_phaseScore_pos (m := 2) ht (Nat.succ_pos 1)] at h
  have hE := hs.trans Ico_subset_Icc_self
  have h₁ : IntegrableOn (fun x => Real.cos (2*(x-β))) E volume :=
    hc.integrableOn_Icc.mono_set hE
  have h₂ : IntegrableOn (fun _ : ℝ => Real.cos (Real.pi * t)) E volume :=
    continuous_const.integrableOn_Icc.mono_set hE
  unfold phaseScore at h
  rw [Nat.cast_ofNat, integral_sub h₁ h₂, setIntegral_const, smul_eq_mul, Measure.real, hv,
    ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ht.1).le] at h
  linarith only [h]

private theorem phase_moment_eq {Γ : Set ℝ} {α ϕ : ℝ} {m : ℕ}
    (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hMeas : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm : 0 < m)
    (he : ∀ᵐ x ∂volume, x ∈ Γ ↔ x ∈ rotSet ϕ (symArcs α m)) :
    (∫ x in Γ, Real.cos ((m : ℝ)*(x-ϕ))) = 2 * Real.sin (Real.pi*α) := by
  let D := Set.Ico (0 : ℝ) (2 * Real.pi)
  let f := phaseScore α m ϕ
  have hi : (∫ x in D, max (f x) 0) = ∫ x in D, Γ.indicator f x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (μ := volume)
      (show MeasurableSet D from measurableSet_Ico)] with x hx hD
    have hs : x ∈ Γ ↔ 0 ≤ f x := hx.trans (mem_rotSet_iff_phaseScore ha hm hD)
    by_cases h : x ∈ Γ
    · rw [Set.indicator_of_mem h, max_eq_left (hs.mp h)]
    · rw [Set.indicator_of_notMem h, max_eq_right (not_le.mp (mt hs.mpr h)).le]
  rw [setIntegral_indicator hMeas, Set.inter_eq_self_of_subset_right hΓ] at hi
  unfold D f at hi
  rw [integral_phaseScore_pos ha hm] at hi
  have hsub := hΓ.trans Ico_subset_Icc_self
  have hc : Continuous (fun x => Real.cos ((m : ℝ) * (x - ϕ))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have h₁ : IntegrableOn (fun x => Real.cos ((m : ℝ) * (x - ϕ))) Γ volume :=
    hc.integrableOn_Icc.mono_set hsub
  have h₂ : IntegrableOn (fun _ : ℝ => Real.cos (Real.pi * α)) Γ volume :=
    continuous_const.integrableOn_Icc.mono_set hsub
  unfold phaseScore at hi
  rw [integral_sub h₁ h₂, setIntegral_const, smul_eq_mul, Measure.real, hv,
    ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ha.1).le] at hi
  linarith only [hi]

private theorem optimal_axis {Γ : Set ℝ} {t β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * t))
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : (∫ x in Γ, Real.sin (2*x)) = 0)
    (he : ∀ᵐ x ∂volume, x ∈ Γ ↔ x ∈ rotSet β (symArcs t 2)) :
    Real.sin (2*β) = 0 ∧ (Real.cos (2*β) = 1 ∨ Real.cos (2*β) = -1) := by
  let C := ∫ x in Γ, Real.cos (2*x)
  let T := 2 * Real.sin (Real.pi*t)
  have hpos : 0 < T := mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ht.1) (by simpa only [mul_one] using
      mul_lt_mul_of_pos_left ht.2 Real.pi_pos))
  have hsub := hs.trans Ico_subset_Icc_self
  have hc : Continuous (fun x : ℝ => Real.cos (2*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsi : Continuous (fun x : ℝ => Real.sin (2*x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hmom (u : ℝ) : (∫ x in Γ, Real.cos (2*(x-u))) = C * Real.cos (2*u) := by
    have hc' : Integrable (fun x : ℝ => Real.cos (2*x)) (volume.restrict Γ) :=
      hc.integrableOn_Icc.mono_set hsub
    have hs' : Integrable (fun x : ℝ => Real.sin (2*x)) (volume.restrict Γ) :=
      hsi.integrableOn_Icc.mono_set hsub
    simp only [mul_sub, Real.cos_sub]
    rw [integral_add (hc'.mul_const (Real.cos (2*u))) (hs'.mul_const (Real.sin (2*u))),
      integral_mul_const, integral_mul_const, hz, zero_mul, add_zero]
  have hupper : C ≤ T := by
    have h := phase_moment_upper hs hm hv ht 0
    simpa only [sub_zero] using h
  have hlower : -C ≤ T := by
    have h := phase_moment_upper hs hm hv ht (Real.pi/2)
    rw [hmom, mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 from two_ne_zero), Real.cos_pi,
      mul_neg, mul_one] at h
    exact h
  have hsharp : C * Real.cos (2*β) = T := by
    have h := phase_moment_eq (m := 2) hs hm hv ht (Nat.succ_pos 1) he
    rw [Nat.cast_ofNat, hmom] at h
    exact h
  have hc0 : Real.cos (2*β) = 1 ∨ Real.cos (2*β) = -1 := by
    rcases le_or_gt 0 C with h | h
    · left
      apply le_antisymm (Real.cos_le_one _)
      by_contra! hlt
      have hp : 0 < C := h.lt_of_ne (by intro eq; rw [← eq, zero_mul] at hsharp; linarith)
      have hh := mul_lt_mul_of_pos_left hlt hp
      rw [hsharp, mul_one] at hh
      exact (not_lt_of_ge hupper) hh
    · right
      apply le_antisymm _ (Real.neg_one_le_cos _)
      by_contra! hlt
      have hh := mul_lt_mul_of_neg_left hlt h
      rw [mul_neg, mul_one, hsharp] at hh
      exact (not_lt_of_ge hlower) hh
  refine ⟨?_, hc0⟩
  have h := Real.sin_sq_add_cos_sq (2*β)
  rcases hc0 with h' | h' <;> rw [h'] at h <;> nlinarith

private theorem horizontal_pair {x t β : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hs : Real.sin (2*β) = 0) (hc : Real.cos (2*β) = 1) :
    x ∈ rotSet β (symArcs t 2) ↔ x ∈ symArcs t 2 := by
  have he : x ∈ rotSet 0 (symArcs t 2) ↔ x ∈ symArcs t 2 := by
    constructor
    · rintro ⟨_, n, hn⟩
      have hD : x - 0 + 2 * Real.pi * (n : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := hn.1
      have hn0 : n = 0 := by
        by_contra h
        rcases (show n ≤ -1 ∨ 1 ≤ n by omega) with h' | h'
        · have hl : (n : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr h'
          rw [Int.cast_neg, Int.cast_one] at hl
          linarith only [mul_le_mul_of_nonneg_left hl Real.two_pi_pos.le, hx.2, hD.1]
        · have hl : ((1 : ℤ) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr h'
          rw [Int.cast_one] at hl
          linarith only [mul_le_mul_of_nonneg_left hl Real.two_pi_pos.le, hx.1, hD.2]
      simpa only [hn0, Int.cast_zero, mul_zero, add_zero, sub_zero] using hn
    · intro h
      exact ⟨hx, 0, by simpa using h⟩
  rw [← he, mem_rotSet_iff_phaseScore (m := 2) (ϕ := β) ht (Nat.succ_pos 1) hx,
    mem_rotSet_iff_phaseScore (m := 2) (ϕ := 0) ht (Nat.succ_pos 1) hx]
  simp only [phaseScore, Nat.cast_ofNat, sub_zero, mul_sub, Real.cos_sub,
    hc, hs, mul_one, mul_zero, add_zero]

private theorem vertical_pair {x t β : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioc (0 : ℝ) Real.pi)
    (hs : Real.sin (2*β) = 0) (hc : Real.cos (2*β) = -1)
    (hne : x ≠ Real.pi/2 - Real.pi*t/2) :
    x ∈ rotSet β (symArcs t 2) ↔
      x ∈ Ioc (Real.pi/2 - Real.pi*t/2) (Real.pi/2 + Real.pi*t/2) := by
  have hD : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩
  have hp := mul_pos Real.pi_pos ht.1
  have hlt : Real.pi * t < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have hb : |Real.pi - 2*x| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have hiff : Real.cos (Real.pi*t) ≤ Real.cos (Real.pi - 2*x) ↔
      |Real.pi - 2*x| ≤ Real.pi*t := by
    rw [← Real.cos_abs (Real.pi-2*x)]
    constructor
    · intro h
      by_contra! h'
      exact (not_lt_of_ge h) (Real.cos_lt_cos_of_nonneg_of_le_pi hp.le hb h')
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hlt.le
  rw [mem_rotSet_iff_phaseScore (m := 2) ht (Nat.succ_pos 1) hD, phaseScore, sub_nonneg,
    Nat.cast_ofNat, mul_sub, Real.cos_sub, hs, hc, mul_neg, mul_one, mul_zero, add_zero,
    ← Real.cos_pi_sub, hiff, abs_le, mem_Ioc]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨lt_of_le_of_ne (by linarith only [h₂]) (Ne.symm hne), by linarith only [h₁]⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem reflectedSector_orientation {Γ : Set ℝ} {a b t β : ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t)
    (h₁ : volume (reflectedSector Γ a b \ rotSet β (symArcs t 2)) = 0)
    (h₂ : volume (rotSet β (symArcs t 2) \ reflectedSector Γ a b) = 0) :
    (volume (reflectedSector Γ a b \ symArcs t 2) = 0 ∧
     volume (symArcs t 2 \ reflectedSector Γ a b) = 0) ∨
    ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) Real.pi),
      sectorWeight Γ a b x = intervalWeight (Real.pi/2 - Real.pi*t/2)
        (Real.pi/2 + Real.pi*t/2) x := by
  let D := reflectedSector Γ a b
  let R := rotSet β (symArcs t 2)
  have he : ∀ᵐ x ∂volume, x ∈ D ↔ x ∈ R := by
    have hl : ∀ᵐ x ∂volume, x ∉ D \ R := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₁
    have hr : ∀ᵐ x ∂volume, x ∉ R \ D := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₂
    filter_upwards [hl, hr] with x hx hy
    exact ⟨fun h => Classical.byContradiction fun hn => hx ⟨h, hn⟩,
      fun h => Classical.byContradiction fun hn => hy ⟨h, hn⟩⟩
  have hD := reflectedSector_sub Γ a b
  obtain ⟨hz, hc⟩ := optimal_axis (β := β) hD (reflectedSector_measurable hs hm a b)
    (volume_reflectedSector hs hm hw) ht (reflectedSector_sine_zero hs hm a b) he
  rcases hc with h | h
  · left
    have heq : ∀ᵐ x ∂volume, x ∈ D ↔ x ∈ symArcs t 2 := by
      filter_upwards [he] with x hx
      by_cases hh : x ∈ Ico (0 : ℝ) (2 * Real.pi)
      · exact hx.trans (horizontal_pair ht hh hz h)
      · exact iff_of_false (fun h => hh (hD h)) (fun h => hh h.1)
    constructor
    · refine measure_mono_null ?_ (ae_iff.mp heq)
      intro x hx
      exact fun h => hx.2 (h.mp hx.1)
    · refine measure_mono_null ?_ (ae_iff.mp heq)
      intro x hx
      exact fun h => hx.2 (h.mpr hx.1)
  · right
    have hexc : ∀ᵐ x ∂volume, x ≠ Real.pi/2 - Real.pi*t/2 := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae hexc,
      ae_restrict_mem (μ := volume) (show MeasurableSet (Ioc (0 : ℝ) Real.pi) from measurableSet_Ioc)]
      with x hx hne hi
    have hmem := hx.trans (vertical_pair ht hi hz h hne)
    have hinside : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨hi.1.le, by linarith only [hi.2, Real.pi_pos]⟩
    change (x ∈ Ico (0 : ℝ) (2 * Real.pi) ∧
      toIcoMod Real.two_pi_pos 0 (a + (b-a)/Real.pi * min x (2*Real.pi-x)) ∈ Γ) ↔ _ at hmem
    rw [and_iff_right hinside, min_eq_left (by linarith only [hi.2])] at hmem
    unfold sectorWeight diskDensity intervalWeight
    by_cases h' : x ∈ Ioc (Real.pi/2 - Real.pi*t/2) (Real.pi/2 + Real.pi*t/2)
    · rw [indicator_of_mem h', indicator_of_mem (hmem.mpr h')]
    · rw [indicator_of_notMem h', indicator_of_notMem (mt hmem.mp h')]

theorem halfEstimate_vertical_strict {w : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hw : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) Real.pi), w x =
      intervalWeight (Real.pi/2 - Real.pi*t/2) (Real.pi/2 + Real.pi*t/2) x)
    (v : ℕ → ℝ) (N : ℕ) :
    ∃ d : ℝ, halfMass w (fun x => halfSeries v N x - d) ≤ t * halfCost v N := by
  let a := Real.pi/2 - Real.pi*t/2
  let b := Real.pi/2 + Real.pi*t/2
  have hp := mul_pos Real.pi_pos ht.1
  have hlt : Real.pi * t < Real.pi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have ha : 0 ≤ a := by unfold a; linarith only [hlt]
  have hb : b ≤ Real.pi := by unfold b; linarith only [hlt]
  have hab : a < b := by unfold a b; linarith only [hp]
  have he : (b - a) / Real.pi = t := by
    rw [show b-a = t*Real.pi by unfold a b; ring, mul_div_cancel_right₀ _ Real.pi_pos.ne']
  let d := intervalShift v N a b
  let f (x : ℝ) := halfSeries v N x - d
  have hmass : halfMass w f = halfMass (intervalWeight a b) f := by
    unfold halfMass
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    exact congrArg (· * (f x)^2) hx
  refine ⟨d, ?_⟩
  change halfMass w f ≤ _
  rw [hmass, intervalWeight_mass ha hab hb]
  simpa only [he] using halfSeries_interval v N ha hab hb

#print axioms reflectedSector_orientation
#print axioms halfEstimate_vertical_strict

end SteklovOdd
