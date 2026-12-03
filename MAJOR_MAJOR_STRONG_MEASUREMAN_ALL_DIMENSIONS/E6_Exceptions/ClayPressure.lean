import MethbokeAddon.WeakFouriermanB.InitialFrontAdmission
import SingularClosure.CriticalSmoothEnergy

/-! # Mean-zero pressure for a periodic Clay solution -/

open Set Filter MeasureTheory SingularClosure
open scoped ContDiff Topology

namespace StrongMeasureman.AllDimensions

noncomputable section

private def cubeMean (F : ℝ × Vec → ℝ) (t : ℝ) : ℝ :=
  ∫ x in unitCube, F (t, x)

private theorem cubeMean_continuousOn {F : ℝ × Vec → ℝ}
    (hF : ContinuousOn F forwardSpacetime) : ContinuousOn (cubeMean F) (Ici 0) := by
  intro t ht
  have hc := MethbokeAddon.WeakFouriermanB.initial_real_cube_integral_continuousOn_Icc
    (t + 2) (fun s x => F (s, x)) (hF.mono (fun _ hz => hz.1)) (t + 1) (by linarith)
  apply (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show t < t + 1 by linarith))] with s hs hst
  exact ⟨hs, hst.le⟩

private theorem forward_uniqueDiff : UniqueDiffOn ℝ forwardSpacetime := by
  have heq : forwardSpacetime = Ici (0 : ℝ) ×ˢ (univ : Set Vec) := by ext; simp [forwardSpacetime]
  rw [heq]
  exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

private def timePartial (F : ℝ × Vec → ℝ) (z : ℝ × Vec) : ℝ :=
  fderivWithin ℝ F forwardSpacetime z (1, 0)

private theorem timePartial_smooth {F : ℝ × Vec → ℝ}
    (hF : ContDiffOn ℝ ∞ F forwardSpacetime) : ContDiffOn ℝ ∞ (timePartial F) forwardSpacetime :=
  (hF.fderivWithin forward_uniqueDiff (by simp)).clm_apply contDiffOn_const

private theorem cubeMean_hasDerivWithinAt {F : ℝ × Vec → ℝ}
    (hF : ContDiffOn ℝ ∞ F forwardSpacetime) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (cubeMean F) (cubeMean (timePartial F) t) (Ici 0) t := by
  have hd := timePartial_smooth hF
  have hpos (s : ℝ) (hs : 0 < s) : HasDerivAt (cubeMean F) (cubeMean (timePartial F) s) s := by
    refine critical_hasDerivAt_real_cube_integral (fun r x => F (r, x))
      (fun r x => timePartial F (r, x)) (hF.continuousOn.mono (fun z hz => (show 0 < z.1 from hz).le))
      (hd.continuousOn.mono (fun z hz => (show 0 < z.1 from hz).le)) ?_ s hs
    intro r hr x
    have hn : forwardSpacetime ∈ 𝓝 (r, x) :=
      continuous_fst.continuousAt (Ici_mem_nhds hr)
    have hder := (hF.contDiffAt hn).differentiableAt (by simp)
    simpa only [timePartial, fderivWithin_of_mem_nhds hn, Function.comp_def, id_eq] using
      hder.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  rcases eq_or_lt_of_le ht with rfl | ht
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    · exact fun u hu => (hpos u hu).differentiableAt.differentiableWithinAt
    · exact (cubeMean_continuousOn hF.continuousOn 0 (by simp)).mono Ioi_subset_Ici_self
    · exact self_mem_nhdsWithin
    · apply ((cubeMean_continuousOn hd.continuousOn 0 (by simp)).mono Ioi_subset_Ici_self).congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hpos u hu).deriv.symm
  · exact (hpos t ht).hasDerivWithinAt

private theorem cubeMean_smooth {F : ℝ × Vec → ℝ} (hF : ContDiffOn ℝ ∞ F forwardSpacetime) :
    ContDiffOn ℝ ∞ (cubeMean F) (Ici 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => exact contDiffOn_zero.mpr (cubeMean_continuousOn hF.continuousOn)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (cubeMean_hasDerivWithinAt hF ht).differentiableWithinAt, by simp, ?_⟩
    exact (ih (timePartial_smooth hF)).congr (fun t ht =>
      (cubeMean_hasDerivWithinAt hF ht).derivWithin ((uniqueDiffOn_Ici 0) t ht))

private theorem cube_volume : volume unitCube = 1 := by
  let K := Icc (0 : Fin 3 → ℝ) 1
  have heq : unitCube = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' K := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi]

/-- At each time subtract the physical cube average of the contender's pressure. -/
def clayNormalizedPressure (p : Pressure) : Pressure :=
  fun t x => p t x - cubeMean (fun z => p z.1 z.2) t

/-- Pressure normalization is smooth up to the initial time and preserves every spatial gradient. -/
theorem clayNormalizedPressure_spec {p : Pressure}
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => p z.1 z.2) forwardSpacetime)
    (hperiod : ∀ t : ℝ, 0 ≤ t → SpatialPeriodic (p t)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec => clayNormalizedPressure p z.1 z.2) forwardSpacetime ∧
    (∀ t : ℝ, 0 ≤ t → SpatialPeriodic (clayNormalizedPressure p t)) ∧
    (∀ t : ℝ, 0 ≤ t → PressureMeanZero (clayNormalizedPressure p t)) ∧
    (∀ t x, SingularClosure.gradient (clayNormalizedPressure p t) x = SingularClosure.gradient (p t) x) := by
  refine ⟨hp.sub ((cubeMean_smooth hp).comp contDiff_fst.contDiffOn (fun _ h => h)), ?_, ?_, ?_⟩
  · intro t ht x i
    simp only [clayNormalizedPressure, hperiod t ht x i]
  · intro t ht
    have hpc : Continuous (p t) := hp.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ht)
    have hi : IntegrableOn (p t) unitCube volume := hpc.continuousOn.integrableOn_compact isCompact_unitCube
    have hc : IntegrableOn (fun _ : Vec => cubeMean (fun z => p z.1 z.2) t) unitCube volume :=
      continuous_const.continuousOn.integrableOn_compact isCompact_unitCube
    refine ⟨hi.sub hc, ?_⟩
    unfold clayNormalizedPressure
    rw [integral_sub hi hc, setIntegral_const]
    simp [Measure.real, cube_volume, cubeMean]
  · intro t x
    unfold SingularClosure.gradient clayNormalizedPressure
    rw [fderiv_sub_const]

end

end StrongMeasureman.AllDimensions
