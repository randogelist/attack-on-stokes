import Spine.SunReflection
import Spine.HalfFull
import Spine.CosineBound

namespace SteklovOdd

open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- A common centered bound for all finite cosine series. -/
def WXRate (w : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ (v : ℕ → ℝ) (N : ℕ), ∃ d : ℝ,
    halfMass w (fun x => halfSeries v N x - d) ≤ c * halfCost v N

private theorem wx_reflected_halfSeries (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    halfSeries v N (2 * Real.pi - x) = halfSeries v N x := by
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_sub, Real.cos_nat_mul_two_pi_sub]

/-- Reflection doubles the boundary integral and the energy together. -/
theorem wxRate_of_first_lower {Γ : Set ℝ}
    (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : HalfWeight (sectorWeight Γ a b) t)
    {L : ℝ} (hL : 0 < L) (hl : L ≤ steklovEig 1 (reflectedSector Γ a b)) :
    WXRate (sectorWeight Γ a b) L⁻¹ := by
  intro v N
  let w := sectorWeight Γ a b
  let d := halfMean w (halfSeries v N) t
  let f (x : ℝ) := halfSeries v N x - d
  have hc := continuous_halfSeries v N
  have hf : Continuous f := hc.sub continuous_const
  have he (x : ℝ) : f (2 * Real.pi - x) = f x := by
    simp only [f, wx_reflected_halfSeries]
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
  rw [le_inv_mul_iff₀ hL]
  change L * halfMass w f ≤ halfCost v N
  linarith only [h]



theorem wxRate_zero {w : ℝ → ℝ} (hw : HalfWeight w 0) : WXRate w 0 := by
  intro v N
  refine ⟨0, ?_⟩
  let f := halfSeries v N
  have hc : Continuous f := continuous_halfSeries v N
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr Real.pi_pos.le) (hc.pow 2).continuousOn
  simp only [sub_zero, zero_mul, halfMass]
  have hi := hw.integrable.mul_continuousOn
    (show Continuous (fun _ : ℝ => f u ^ 2) from continuous_const).continuousOn
  have h : (∫ x in (0 : ℝ)..Real.pi, w x * f u ^ 2) = 0 := by
    rw [intervalIntegral.integral_mul_const, hw.mass, mul_zero, zero_mul]
  exact (intervalIntegral.integral_mono_on Real.pi_pos.le (hw.sq_int hc) hi
    (fun x hx => mul_le_mul_of_nonneg_left (hu hx) (hw.bounds x hx).1)).trans h.le

theorem wxHalfWeight {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b t : ℝ} (hab : a < b)
    (he : (∫ x in a..b, diskDensity Γ x) = (b-a)*t) :
    HalfWeight (sectorWeight Γ a b) t := by
  apply sectorWeight_half hm hab
  rw [integral_mirrorArg hab _ (diskDensity_integrable hm), he, ← mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hab).ne']

#print axioms wxRate_zero
#print axioms wxRate_of_first_lower

end SteklovOdd
