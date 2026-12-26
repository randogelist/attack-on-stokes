import Spine.HalfSector
import Spine.HalfMean
import Spine.SunTrial

/-! Reflection gives a measurable disk partition. A lower bound for its
first eigenvalue controls the centered finite cosine estimate. -/

namespace SteklovOdd

open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private noncomputable def sectorFold (a b x : ℝ) : ℝ :=
  a + (b-a) / Real.pi * min x (2 * Real.pi - x)

def reflectedSector (Γ : Set ℝ) (a b : ℝ) : Set ℝ :=
  Ico (0 : ℝ) (2 * Real.pi) ∩
    {x | toIcoMod Real.two_pi_pos 0 (sectorFold a b x) ∈ Γ}

theorem reflectedSector_sub (Γ : Set ℝ) (a b : ℝ) :
    reflectedSector Γ a b ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1

theorem reflectedSector_measurable {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (a b : ℝ) : MeasurableSet (reflectedSector Γ a b) := by
  have hc : Continuous (sectorFold a b) :=
    continuous_const.add (continuous_const.mul
      (continuous_id.min (continuous_const.sub continuous_id)))
  have he : {x | toIcoMod Real.two_pi_pos 0 (sectorFold a b x) ∈ Γ} =
      ⋃ j : ℤ, (fun x => sectorFold a b x - j • (2 * Real.pi)) ⁻¹' Γ := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    constructor
    · intro hx
      exact ⟨toIcoDiv Real.two_pi_pos 0 (sectorFold a b x), hx⟩
    · rintro ⟨j, hj⟩
      have hh : toIcoMod Real.two_pi_pos 0 (sectorFold a b x - j • (2 * Real.pi)) =
          sectorFold a b x - j • (2 * Real.pi) :=
        (toIcoMod_eq_self Real.two_pi_pos).mpr (by simpa only [zero_add] using hs hj)
      rw [toIcoMod_sub_zsmul] at hh
      rwa [hh]
  unfold reflectedSector
  rw [he]
  exact measurableSet_Ico.inter (MeasurableSet.iUnion fun _ =>
    hm.preimage (hc.sub continuous_const).measurable)

private theorem sector_fold_density {Γ : Set ℝ} {a b x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    diskDensity (reflectedSector Γ a b) x = diskDensity Γ (sectorFold a b x) := by
  rw [diskDensity_eqOn _ hx]
  by_cases hh : toIcoMod Real.two_pi_pos 0 (sectorFold a b x) ∈ Γ <;>
    simp [reflectedSector, diskDensity, hx, hh]

theorem integral_reflectedSector {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ x, f (2 * Real.pi - x) = f x) :
    (∫ x in reflectedSector Γ a b, f x) =
      2 * ∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ a b x * f x := by
  let D := reflectedSector Γ a b
  let g (x : ℝ) := diskDensity D x * f x
  have hd : MeasurableSet D := reflectedSector_measurable hs hm a b
  have hi : ∀ u v, IntervalIntegrable g volume u v := diskDensity_mul_integrable hd hf
  have hleft (x : ℝ) (hx : x ∈ Icc (0 : ℝ) Real.pi) :
      diskDensity D x = sectorWeight Γ a b x := by
    have hu : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨hx.1, by linarith only [hx.2, Real.pi_pos]⟩
    unfold D
    rw [sector_fold_density hu, sectorFold, sectorWeight, min_eq_left (by linarith only [hx.2])]
  have hright : (∫ x in (0 : ℝ)..Real.pi, g (2 * Real.pi - x)) =
      ∫ x in Real.pi..2 * Real.pi, g x := by
    rw [intervalIntegral.integral_comp_sub_left g, sub_zero,
      show 2 * Real.pi - Real.pi = Real.pi by ring]
  rw [← diskDensity_mul_integral (reflectedSector_sub Γ a b) hd f]
  change (∫ x in (0 : ℝ)..2 * Real.pi, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _),
    ← hright, two_mul (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ a b x * f x)]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact congrArg (· * f x) (hleft x hx)
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    change diskDensity D (2 * Real.pi - x) * f (2 * Real.pi - x) =
      sectorWeight Γ a b x * f x
    rw [he, ← hleft x hx]
    rcases hx.1.eq_or_lt with h | h
    · subst x
      rw [sub_zero, ← zero_add (2 * Real.pi), diskDensity_periodic D 0]
    · have h₁ : 2 * Real.pi - x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith only [hx.2, Real.pi_pos], sub_lt_self _ h⟩
      have h₂ : x ∈ Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨hx.1, by linarith only [hx.2, Real.pi_pos]⟩
      unfold D
      rw [sector_fold_density h₁, sector_fold_density h₂]
      simp only [sectorFold, sub_sub_cancel, min_comm (2 * Real.pi - x) x]

theorem volume_reflectedSector {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) {a b t : ℝ} (hw : HalfWeight (sectorWeight Γ a b) t) :
    volume (reflectedSector Γ a b) = ENNReal.ofReal (2 * Real.pi * t) := by
  have hfin : volume (reflectedSector Γ a b) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (reflectedSector_sub Γ a b)) ?_)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have he := integral_reflectedSector hs hm a b
    (f := fun _ => (1 : ℝ)) continuous_const (fun _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hw.mass, ← mul_assoc] at he
  exact (ENNReal.ofReal_toReal hfin).symm.trans (congrArg ENNReal.ofReal he)

private theorem reflected_halfSeries (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N (2 * Real.pi - x) = halfSeries v N x := by
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_sub, Real.cos_nat_mul_two_pi_sub]

/-- Reflection doubles the boundary integral and the energy together. -/
theorem halfEstimate_of_first_lower {Γ : Set ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t)
    (hl : oddCosInf t ≤ steklovEig 1 (reflectedSector Γ a b)) :
    HalfEstimate (sectorWeight Γ a b) t := by
  intro v N
  let w := sectorWeight Γ a b
  let d := halfMean w (halfSeries v N) t
  let f (x : ℝ) := halfSeries v N x - d
  have hc := continuous_halfSeries v N
  have hf : Continuous f := hc.sub continuous_const
  have he (x : ℝ) : f (2 * Real.pi - x) = f x := by
    simp only [f, reflected_halfSeries]
  have hz : (∫ x in (0 : ℝ)..Real.pi, w x * f x) = 0 := by
    have hi := hw.integrable.mul_continuousOn hc.continuousOn
    have hj := hw.integrable.mul_continuousOn
      (show Continuous (fun _ : ℝ => d) from continuous_const).continuousOn
    have hmean : d * (Real.pi * t) = ∫ x in (0 : ℝ)..Real.pi, w x * halfSeries v N x :=
      div_mul_cancel₀ _ (mul_pos Real.pi_pos ht.1).ne'
    have hw' : (∫ x in (0 : ℝ)..Real.pi, w x) = Real.pi * t := hw.mass
    simp only [f, mul_sub]
    rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_mul_const, hw',
      mul_comm _ d, hmean, sub_self]
  obtain ⟨p, hp, hE⟩ := exists_half_trial v N d
  have hpf : trigEval p = f := funext hp
  have hpz : (∫ x in reflectedSector Γ a b, trigEval p x) = 0 := by
    rw [hpf, integral_reflectedSector hs hm a b hf he, hz, mul_zero]
  have hpm : bdryL2 (reflectedSector Γ a b) p = 2 * halfMass w f := by
    unfold bdryL2
    rw [hpf, integral_reflectedSector hs hm a b (f := fun x => f x ^ 2)
      (hf.pow 2) (fun x => by rw [he]), halfMass]
  have hv : 0 < volume (reflectedSector Γ a b) := by
    rw [volume_reflectedSector hs hm hw]
    exact ENNReal.ofReal_pos.mpr (mul_pos Real.two_pi_pos ht.1)
  have h := (mul_le_mul_of_nonneg_right hl (mass_nonneg _ p)).trans
    (first_mul_mass_le (reflectedSector_sub Γ a b)
      (reflectedSector_measurable hs hm a b) hv p hpz)
  rw [hpm, hE] at h
  refine ⟨d, ?_⟩
  rw [oddCosRecip_interior ht, le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_oddCosInf ht))]
  change oddCosInf t * halfMass w f ≤ halfCost v N
  linarith only [h]

end SteklovOdd
