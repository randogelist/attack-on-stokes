import XRegular.QFAMildDissipation

/-! The local nonlinear mild solution satisfies the exact spectral enstrophy
balance with work from its Leray-projected convection. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open scoped FourierTransform ENNReal Interval

private theorem vector_heat_energy {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ComplexVector)
    {t : ℝ} (ht : 0 ≤ t) (k : ℝ)
    (a e : ComplexVector) (U F : ℝ → ComplexVector) (hf : IntervalIntegrable F volume 0 t)
    (ends : ∀ i, inner ℝ (b i) e = forcedHeatMode k (inner ℝ (b i) a) (fun s => -inner ℝ (b i) (F s)) t)
    (path : ∀ i, (fun s => inner ℝ (b i) (U s)) =ᵐ[volume.restrict (Ioc 0 t)]
      forcedHeatMode k (inner ℝ (b i) a) (fun s => -inner ℝ (b i) (F s))) :
    ‖e‖^2 + 2*k * (∫ s in (0 : ℝ)..t, ‖U s‖^2) =
      ‖a‖^2 - 2 * ∫ s in (0 : ℝ)..t, inner ℝ (F s) (U s) := by
  let L := fun i => innerSL ℝ (b i)
  let m := fun i => forcedHeatMode k (L i a) (fun s => -L i (F s))
  have hs i : IntervalIntegrable (fun s => -L i (F s)) volume 0 t :=
    (show IntervalIntegrable (fun s => L i (F s)) volume 0 t from
      ⟨(L i).integrable_comp hf.1, (L i).integrable_comp hf.2⟩).neg
  have hc i : ContinuousOn (m i) (uIcc 0 t) := (forcedHeatMode_evolution k _ _ (hs i)).1.continuousOn
  have he i := forcedHeatMode_energy k (L i a) _ (hs i)
  have he' i : (L i e)^2 + (2*k) * (∫ s in (0 : ℝ)..t, m i s ^ 2) =
      (L i a)^2 + 2 * ∫ s in (0 : ℝ)..t, -L i (F s) * m i s := by
    rw [show L i e = m i t from ends i]
    exact he i
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he' i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [← intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun i s => m i s ^ 2) (fun i _ => ((hc i).pow 2).intervalIntegrable),
    ← intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun i s => -L i (F s) * m i s) (fun i _ => (hs i).mul_continuousOn (hc i))] at h
  change (∑ i, inner ℝ (b i) e ^ 2) + _ = (∑ i, inner ℝ (b i) a ^ 2) + _ at h
  rw [b.sum_sq_inner_right, b.sum_sq_inner_right] at h
  have allModes := ae_all_iff.2 path
  have hsquare : (∫ s in (0 : ℝ)..t, ∑ i, (m i s)^2) = ∫ s in (0 : ℝ)..t, ‖U s‖^2 := by
    simp only [intervalIntegral.integral_of_le ht]
    apply integral_congr_ae
    filter_upwards [allModes] with s hmode
    exact (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (hmode i).symm).trans (b.sum_sq_inner_right _)
  have hwork : (∫ s in (0 : ℝ)..t, ∑ i, -L i (F s) * m i s) =
      -(∫ s in (0 : ℝ)..t, inner ℝ (F s) (U s)) := by
    simp only [intervalIntegral.integral_of_le ht, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [allModes] with s hmode
    simp only [neg_mul, Finset.sum_neg_distrib, neg_inj]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (b.sum_inner_mul_inner (F s) (U s))
    rw [show m i s = L i (U s) from (hmode i).symm]
    exact congrArg (· * L i (U s)) (real_inner_comm (F s) (b i))
  rw [hsquare, hwork] at h
  linarith

/-- Heat damping rate at frequency ξ for viscosity ν on ℝ³. -/
noncomputable def heatDampingRate (ν : ℝ) (ξ : Space) : ℝ := 4 * Real.pi^2 * ν * ‖ξ‖^2

private theorem weighted_spectrum_integrable (ν : ℝ) (d : PhysicalH1Sigma) :
    Integrable (fun ξ => heatDampingRate ν ξ * ‖(𝓕 (complexifyL2 (d.val 0)) : ComplexL2) ξ‖^2) := by
  apply ((H1Spectral.integrable_fourier_weighted (physicalH1Sigma_weakGradient d)).const_mul
    (4 * Real.pi^2 * ν)).congr
  exact Eventually.of_forall fun _ => (mul_assoc _ _ _).symm

set_option maxHeartbeats 550000 in
/-- The Euclidean H¹ mild window satisfies the exact weighted spectral energy
identity at each time, using its original datum at zero and the Fourier
transform of its actual projected convection on the right. -/
theorem h1_mild_window_spectral_enstrophy {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) :
    ∃ U F : ℝ × Space → ComplexVector, Measurable U ∧ Measurable F ∧
      (∀ t : Icc (0 : ℝ) w.duration, (fun ξ => U (t.val,ξ)) =ᵐ[volume]
        (𝓕 (complexifyL2 ((w.path.val.1 t).val 0)) : ComplexL2)) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 w.duration), (fun ξ => F (s,ξ)) =ᵐ[volume]
        (𝓕 (complexifyL2 (LerayMultiplier.realLeray (restartConvection w.path w.path s))) : ComplexL2)) ∧
      (∀ t : Icc (0 : ℝ) w.duration,
        let μ := (volume.restrict (Ioc 0 t.val)).prod (volume : Measure Space)
        let k := heatDampingRate ν
        Integrable (fun z : ℝ × Space => k z.2 ^ 2 * ‖U z‖^2) μ ∧
        Integrable (fun z : ℝ × Space => k z.2 * inner ℝ (F z) (U z)) μ ∧
        (∫ ξ, k ξ * ‖U (t.val,ξ)‖^2) + 2 * (∫ z, k z.2^2 * ‖U z‖^2 ∂μ) =
          (∫ ξ, k ξ * ‖(𝓕 (complexifyL2 (d.val 0)) : ComplexL2) ξ‖^2) -
            2 * ∫ z, k z.2 * inner ℝ (F z) (U z) ∂μ) := by
  obtain ⟨U, hU, trace, hD⟩ := h1_mild_window_spectral_dissipation w
  obtain ⟨F, hF, hf, hrep⟩ := exists_restart_forcing_fourier w.path
  let k := heatDampingRate ν
  let A := (𝓕 (complexifyL2 (d.val 0)) : ComplexL2)
  let c := 4 * Real.pi^2 * ν
  have hk : Measurable k := by
    change Measurable (fun ξ : Space => 4 * Real.pi^2 * ν * ‖ξ‖^2)
    fun_prop
  have hkn (ξ : Space) : 0 ≤ k ξ := by dsimp [k, heatDampingRate]; positivity
  refine ⟨U, F, hU, hF, trace, hrep, ?_⟩
  intro t
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t.val)
  let diss := fun z : ℝ × Space => k z.2^2 * ‖U z‖^2
  let work := fun z : ℝ × Space => k z.2 * inner ℝ (F z) (U z)
  have reduceμ : μ.prod (volume : Measure Space) ≤ (volume.restrict (Ioc 0 w.duration)).prod volume :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl) le_rfl
  have hd : Integrable diss (μ.prod volume) := by
    refine ((hD.mono_measure reduceμ).const_mul (c^2)).congr (Eventually.of_forall fun z => ?_)
    dsimp [diss,k,heatDampingRate,c]
    ring
  have hs := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hs' := hs.mono_measure reduceμ
  have hw : Integrable work (μ.prod volume) := by
    apply (hs'.add hd).mono' (((hk.comp measurable_snd).mul (hF.inner hU)).aestronglyMeasurable)
    filter_upwards with z
    change ‖k z.2 * inner ℝ (F z) (U z)‖ ≤ ‖F z‖^2 + k z.2^2 * ‖U z‖^2
    rw [norm_mul, Real.norm_of_nonneg (hkn _)]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) (F z) (U z)) (hkn _)).trans ?_
    nlinarith only [sq_nonneg (‖F z‖ - k z.2 * ‖U z‖), sq_nonneg ‖F z‖, sq_nonneg (k z.2 * ‖U z‖)]
  refine ⟨hd, hw, ?_⟩
  change (∫ ξ, k ξ * ‖U (t.val,ξ)‖^2) + 2 * (∫ z, diss z ∂μ.prod volume) =
    (∫ ξ, k ξ * ‖A ξ‖^2) - 2 * (∫ z, work z ∂μ.prod volume)
  by_cases zero : t.val = 0
  · have hdatum : w.path.val.1 t = d := by
      have hzero : t = (⟨0, le_rfl, w.duration_pos.le⟩ : Icc (0 : ℝ) w.duration) := Subtype.ext zero
      rw [hzero, w.initial]
    have hu := trace t
    rw [hdatum] at hu
    have hμ : μ = 0 := by simp [μ, zero]
    simp only [hμ, Measure.zero_prod, integral_zero_measure, mul_zero, add_zero, sub_zero]
    exact integral_congr_ae (hu.mono fun ξ hξ => congrArg (fun q : ComplexVector => k ξ * ‖q‖^2) hξ)
  have ht := lt_of_le_of_ne t.property.1 (Ne.symm zero)
  let b := stdOrthonormalBasis ℝ ComplexVector
  let L := fun i => innerSL ℝ (b i)
  let mode := fun i (z : ℝ × Space) =>
    forcedHeatMode (k z.2) (L i (A z.2)) (fun s => -L i (F (s,z.2))) z.1
  have hm i : Measurable (mode i) := by
    let a := fun ξ : Space => L i (A ξ)
    let src := fun z : Space × ℝ => -L i (F (z.2,z.1))
    have ha : Measurable a := (L i).continuous.measurable.comp (Lp.stronglyMeasurable A).measurable
    have hsrc : Measurable src := ((L i).continuous.measurable.comp (hF.comp measurable_swap)).neg
    have hm' := measurable_forcedHeatMode hk ha hsrc
    change Measurable ((fun z : Space × ℝ => forcedHeatMode (k z.1) (a z.1) (fun s => src (z.1,s)) z.2) ∘ (Prod.swap : ℝ × Space → Space × ℝ))
    exact hm'.comp measurable_swap
  have eqAt i (s : Icc (0 : ℝ) w.duration) (hs : 0 < s.val) :
      (fun ξ => L i (U (s.val,ξ))) =ᵐ[volume] fun ξ => mode i (s.val,ξ) :=
    ((trace s).fun_comp (L i)).trans (h1_mild_window_fourier_mode w hF hf hrep (L i) s hs)
  have hAll i : ∀ᵐ ξ ∂(volume : Measure Space), ∀ᵐ s ∂μ, L i (U (s,ξ)) = mode i (s,ξ) := by
    have hjoint : (fun z => L i (U z)) =ᵐ[μ.prod volume] mode i := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun ((L i).continuous.measurable.comp hU) (hm i))).2
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := t.val))] with s hs
      exact eqAt i ⟨s,hs.1.le,hs.2.trans t.property.2⟩ hs.1
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hjoint)
  have fiber : ∀ᵐ ξ ∂(volume : Measure Space),
      k ξ * ‖U (t.val,ξ)‖^2 + 2 * (∫ s, diss (s,ξ) ∂μ) =
        k ξ * ‖A ξ‖^2 - 2 * ∫ s, work (s,ξ) ∂μ := by
    filter_upwards [ae_all_iff.2 (fun i => eqAt i t ht), ae_all_iff.2 hAll, hs'.prod_left_ae]
      with ξ hend hpath hfi
    have hfi' : MemLp (fun s => F (s,ξ)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hfi
    have hinterval := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 (hfi'.integrable (by norm_num))
    have h := vector_heat_energy b ht.le (k ξ) (A ξ) (U (t.val,ξ)) (fun s => U (s,ξ)) (fun s => F (s,ξ)) hinterval hend hpath
    simp only [intervalIntegral.integral_of_le ht.le] at h
    simp only [diss, work, integral_const_mul]
    nlinarith only [congrArg (fun q : ℝ => k ξ * q) h]
  have hi : Integrable (fun ξ => k ξ * ‖A ξ‖^2) := weighted_spectrum_integrable ν d
  have he : Integrable (fun ξ => k ξ * ‖U (t.val,ξ)‖^2) :=
    (weighted_spectrum_integrable ν (w.path.val.1 t)).congr
      ((trace t).symm.mono fun ξ hξ => congrArg (fun q : ComplexVector => k ξ * ‖q‖^2) hξ)
  have h := integral_congr_ae fiber
  have hdi : Integrable (fun ξ => 2 * ∫ s, diss (s,ξ) ∂μ) := hd.swap.integral_prod_left.const_mul 2
  have hwi : Integrable (fun ξ => 2 * ∫ s, work (s,ξ) ∂μ) := hw.swap.integral_prod_left.const_mul 2
  rw [integral_add he hdi, integral_sub hi hwi, integral_const_mul,
    integral_const_mul] at h
  rw [integral_prod_symm diss hd, integral_prod_symm work hw]
  exact h

end AttackOnStokes.QFAEquivalence3
