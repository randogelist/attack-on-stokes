import Spine.SunTrial
import Spine.SunLower

/-! First-index min–max as a bound for the variance of every finite trace. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sun_cancel_row (m : Fin 2 → ℝ) :
    ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∑ j, m j * c j = 0 := by
  by_cases hm : m 0 = 0
  · let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    refine ⟨c, ?_, ?_⟩
    · intro he
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun he 0)
    · simp [c, hm]
  · let c : Fin 2 → ℝ := fun i => if i = 0 then m 1 else -m 0
    refine ⟨c, ?_, ?_⟩
    · intro he
      apply hm
      simpa [c] using congrFun he 1
    · rw [Fin.sum_univ_two]
      change m 0 * m 1 + m 1 * (-m 0) = 0
      ring

/-- On every two-dimensional trial one scalar cancellation gives a centered
trace. The reverse bound uses the constant mode and the centered trace. -/
theorem first_lower_iff_centered {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : 0 < volume Γ) {L : ℝ} :
    L ≤ steklovEig 1 Γ ↔ ∀ p : TrigPoly, (∫ x in Γ, trigEval p x) = 0 →
      L * bdryL2 Γ p ≤ dirichletEnergy p := by
  constructor
  · intro h p hz
    exact (mul_le_mul_of_nonneg_right h (mass_nonneg Γ p)).trans
      (first_mul_mass_le hs hm hv p hz)
  intro h
  have ha : (1/2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨v, hvi, _⟩ := symmetric_upper_trials
    (orthogonalTrials_of_oddCosInf (k := 1) (r := 1) ha one_pos rfl le_rfl) 1 one_pos
  refine steklovEig_lower ⟨v, hvi.transfer hs hv⟩ (trialValues_bdd hs) ?_
  intro u hu
  let m (j : Fin 2) := ∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * trigEval (u j) x
  obtain ⟨c, hc, hz⟩ := sun_cancel_row m
  refine ⟨c, hc, (le_div_iff₀ (hu c hc)).mpr (h _ ?_)⟩
  rw [← diskDensity_mul_integral hs hm, trialMoment_sum (diskDensity_integrable hm) u c]
  exact hz

/-- Subtracting a scalar translates the trace at zero energy cost. -/
theorem sun_shift_trial (p : TrigPoly) (d : ℝ) :
    ∃ q : TrigPoly, (∀ x, trigEval q x = trigEval p x - d) ∧
      dirichletEnergy q = dirichletEnergy p := by
  let u : Fin 2 → TrigPoly := fun i => if i = 0 then p else oneMode
  let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else -d
  let q := ∑ j, c j • u j
  refine ⟨q, ?_, ?_⟩
  · intro x
    unfold q
    rw [trigEval_trialSum (k := 1) u c, Fin.sum_univ_two]
    change 1 * trigEval p x + -d * trigEval oneMode x = _
    rw [eval_oneMode, one_mul, mul_one, sub_eq_add_neg]
  · have he (v : TrigPoly) : energyPair q v = energyPair p v := by
      unfold q
      rw [energyPair_sum (k := 1) u c, Fin.sum_univ_two]
      change 1 * energyPair p v + -d * energyPair oneMode v = _
      rw [energyPair_oneMode, mul_zero, one_mul, add_zero]
    rw [← energyPair_self, he, energyPair_comm, he, energyPair_self]

noncomputable def sunMean (Γ : Set ℝ) (p : TrigPoly) : ℝ :=
  (∫ x in Γ, trigEval p x) / volume.real Γ

noncomputable def sunVariance (Γ : Set ℝ) (p : TrigPoly) : ℝ :=
  ∫ x in Γ, (trigEval p x - sunMean Γ p)^2

/-- Exact first-index criterion in unnormalized boundary variance. -/
theorem first_lower_iff_variance {Γ : Set ℝ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : 0 < volume Γ) {L : ℝ} :
    L ≤ steklovEig 1 Γ ↔ ∀ p : TrigPoly, L * sunVariance Γ p ≤ dirichletEnergy p := by
  rw [first_lower_iff_centered hs hm hv]
  constructor
  · intro h p
    have hfin : volume Γ ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono hs) ?_)
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hpos : 0 < volume.real Γ := ENNReal.toReal_pos hv.ne' hfin
    have hsub := hs.trans Set.Ico_subset_Icc_self
    have hi : IntegrableOn (trigEval p) Γ volume :=
      (analyticOnNhd_trigEval p).continuous.integrableOn_Icc.mono_set hsub
    have hj : IntegrableOn (fun _ : ℝ => sunMean Γ p) Γ volume :=
      continuous_const.integrableOn_Icc.mono_set hsub
    obtain ⟨q, hq, he⟩ := sun_shift_trial p (sunMean Γ p)
    have hz : (∫ x in Γ, trigEval q x) = 0 := by
      simp only [hq]
      rw [integral_sub hi hj, setIntegral_const, smul_eq_mul, sunMean,
        mul_div_cancel₀ _ hpos.ne', sub_self]
    have hl := h q hz
    simpa only [bdryL2, hq, he, sunVariance] using hl
  · intro h p hz
    simpa only [sunVariance, sunMean, hz, zero_div, sub_zero, bdryL2] using h p

#print axioms first_lower_iff_centered
#print axioms first_lower_iff_variance

end SteklovOdd
