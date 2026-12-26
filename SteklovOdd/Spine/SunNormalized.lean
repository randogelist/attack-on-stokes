import Spine.SunVariance
import Spine.SunTraceValue
import Spine.WXNonzero

/-! A sequence of near-minimal first eigenvalues can be tested using
polynomials of unit boundary variance. Removing the constant Fourier
coefficient allows compactness without changing that variance. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem sun_first_nonneg {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (hv : 0 < volume Γ) : 0 ≤ steklovEig 1 Γ := by
  refine (first_lower_iff_centered hs hm hv).mpr ?_
  intro p _
  rw [zero_mul]
  exact energy_nonneg p

theorem sun_normalized_trial {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) (hv : 0 < volume Γ) {L : ℝ} (hl : steklovEig 1 Γ < L) :
    ∃ p : TrigPoly, sunVariance Γ p = 1 ∧ dirichletEnergy p < L := by
  have hn := mt (first_lower_iff_centered hs hm hv (L := L)).mpr (not_le_of_gt hl)
  replace hn := not_forall.mp hn
  obtain ⟨p, hn⟩ := hn
  obtain ⟨hz, he⟩ := Classical.not_imp.mp hn
  replace he := lt_of_not_ge he
  have hL := (sun_first_nonneg hs hm hv).trans_lt hl
  have hp : 0 < bdryL2 Γ p := by
    exact pos_of_mul_pos_right ((energy_nonneg _).trans_lt he) hL.le
  let c := (Real.sqrt (bdryL2 Γ p))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hc2 : c ^ 2 = (bdryL2 Γ p)⁻¹ := by
    unfold c
    rw [inv_pow, Real.sq_sqrt hp.le]
  have hzero : (∫ x in Γ, trigEval (c • p) x) = 0 := by
    simp only [trigEval_scale p hc.ne', integral_const_mul, hz, mul_zero]
  refine ⟨c • p, ?_, ?_⟩
  · have hmass : bdryL2 Γ (c • p) = 1 := by
      rw [mass_scale Γ p hc.ne', hc2, inv_mul_cancel₀ hp.ne']
    simpa only [sunVariance, sunMean, hzero, zero_div, sub_zero, bdryL2] using hmass
  · rw [energy_scale p hc.ne', hc2, mul_comm, ← div_eq_mul_inv]
    exact (div_lt_iff₀ hp).mpr he

private theorem sun_shift_sq {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2*Real.pi))
    (p : TrigPoly) (c : ℝ) :
    (∫ x in Γ, (trigEval p x - c)^2) =
      (∫ x in Γ, (trigEval p x)^2) - 2*c*(∫ x in Γ, trigEval p x) +
        volume.real Γ * c^2 := by
  have hc := (analyticOnNhd_trigEval p).continuous
  have hsub := hs.trans Ico_subset_Icc_self
  have hi : IntegrableOn (trigEval p) Γ volume := hc.integrableOn_Icc.mono_set hsub
  have hj : IntegrableOn (fun x => trigEval p x ^ 2) Γ volume :=
    (hc.pow 2).integrableOn_Icc.mono_set hsub
  have hk : IntegrableOn (fun _ : ℝ => c^2) Γ volume :=
    continuous_const.integrableOn_Icc.mono_set hsub
  have h (x : ℝ) : (trigEval p x - c)^2 = (trigEval p x)^2 - 2*c*trigEval p x + c^2 := by ring
  have hdiff : IntegrableOn (fun x => trigEval p x ^ 2 - 2*c*trigEval p x) Γ volume :=
    hj.sub (hi.const_mul (2*c))
  simp only [h]
  rw [integral_add hdiff hk, integral_sub hj (hi.const_mul (2*c)),
    integral_const_mul, setIntegral_const, smul_eq_mul]

theorem sun_trace_variance_shift {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2*Real.pi))
    {m : ℝ} (hm : 0 < m) (hv : volume Γ = ENNReal.ofReal m) (p : TrigPoly) (c : ℝ) :
    sunTraceVariance m Γ (fun x => trigEval p x - c) = sunVariance Γ p := by
  have hsub := hs.trans Ico_subset_Icc_self
  have hi : IntegrableOn (trigEval p) Γ volume :=
    (analyticOnNhd_trigEval p).continuous.integrableOn_Icc.mono_set hsub
  have hj : IntegrableOn (fun _ : ℝ => c) Γ volume := continuous_const.integrableOn_Icc.mono_set hsub
  have hvol : volume.real Γ = m := by rw [measureReal_def, hv, ENNReal.toReal_ofReal hm.le]
  unfold sunTraceVariance sunVariance
  rw [sun_shift_sq hs, sun_shift_sq hs, integral_sub hi hj, setIntegral_const, smul_eq_mul,
    sunMean, hvol]
  field_simp
  ring

theorem sun_half_le_first {Γ : Set ℝ} (hs : Γ ⊆ Ico (0 : ℝ) (2*Real.pi))
    (he : MeasurableSet Γ) {m : ℝ} (hm : 0 < m) (hv : volume Γ = ENNReal.ofReal m) :
    1/2 ≤ steklovEig 1 Γ := by
  have hv' : 0 < volume Γ := by rw [hv]; exact ENNReal.ofReal_pos.mpr hm
  refine (first_lower_iff_variance hs he hv').mpr ?_
  intro p
  let g (x : ℝ) := trigEval p x - p.1 0
  have hc : Continuous g := (analyticOnNhd_trigEval p).continuous.sub continuous_const
  have hi : IntegrableOn (fun x => g x ^ 2) (Ico (0 : ℝ) (2*Real.pi)) :=
    (hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have h₁ : sunVariance Γ p ≤ ∫ x in Γ, g x ^ 2 := by
    rw [← sun_trace_variance_shift hs hm hv p (p.1 0)]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) hm.le)
  have h₂ := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (show Γ ≤ᵐ[(volume : Measure ℝ)] Ico (0 : ℝ) (2*Real.pi) from
      Eventually.of_forall fun _ hx => hs hx)
  have h₃ := wx_trace_bound p
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at h₃
  have h₄ := WXCut.cut_off_modes p 1
  simp only [Nat.cast_one, one_mul, Finset.range_one, Finset.erase_singleton,
    Finset.sum_empty, zero_add] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ Real.pi_pos.le
  rw [mul_div_cancel₀ _ Real.pi_pos.ne'] at h₅
  linarith only [h₁.trans (h₂.trans h₃), h₅]

#print axioms sun_half_le_first
#print axioms sun_normalized_trial
#print axioms sun_trace_variance_shift

end SteklovOdd
