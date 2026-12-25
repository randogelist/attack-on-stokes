import Mo152672.Spine.S07a_ProbabilityIntegralBound

/-! PreLean: strong convergence of the raw probability average of
translated differences, specialized to the normalized Sobolev bump.
The final identity with the convolution difference is kept a separate
receiver so the finite-p estimate can be checked in isolation. -/
namespace OMA.S_mo_152672.Spine
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ}

theorem mo_translate_error_tendsto {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume) :
    Tendsto (fun t : Euc d =>
      eLpNorm (fun x => g (x-t)-g x) p volume) (𝓝 0) (𝓝 0) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let G := hg.toLp g
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
    (fun a : Euc d => lpTranslate (d := d) a G) g hg).mp
    (lpTranslate_tendsto_zero (d := d) hpt G)
  have he (a : Euc d) :
      eLpNorm (⇑(lpTranslate (d := d) a G)-g) p volume =
        eLpNorm (fun x => g (x+a)-g x) p volume := by
    apply eLpNorm_congr_ae
    have hm := measurePreserving_add_right (volume : Measure (Euc d)) a
    have hc := (Lp.coeFn_compMeasurePreserving G hm).trans
      (hm.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
    filter_upwards [hc] with x hx
    change lpTranslate a G x-g x = g (x+a)-g x
    change (lpTranslate (d := d) a G) x = g (x+a) at hx
    rw [hx]
  have hplus : Tendsto (fun a : Euc d =>
      eLpNorm (fun x => g (x+a)-g x) p volume) (𝓝 0) (𝓝 0) := by
    exact ht.congr' (Eventually.of_forall he)
  have hneg : Tendsto (fun t : Euc d => -t) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun t : Euc d => -t) (𝓝 (0 : Euc d))
        (𝓝 (-(0 : Euc d))) := continuous_neg.continuousAt
    simpa only [neg_zero] using h
  simpa only [Function.comp_def,sub_eq_add_neg] using hplus.comp hneg

theorem mo_probability_translation_error_tendsto
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume) (hgm : Measurable g)
    (ν : ℕ → Measure (Euc d)) (hν : ∀ n, IsProbabilityMeasure (ν n))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ n, ∀ᵐ t ∂ν n, t ∈ Metric.ball 0 (r n)) :
    Tendsto (fun n => eLpNorm
      (fun x => ∫ t, g (x-t)-g x ∂ν n) p volume) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le bot_le)
  · intro b hb
    obtain ⟨ε,hε,hεb⟩ := exists_between hb
    have hev := (mo_translate_error_tendsto hp hpt g hg).eventually
      (Iio_mem_nhds hε)
    obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp hev
    filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with n hn
    letI : IsProbabilityMeasure (ν n) := hν n
    have hbound : ∀ᵐ t ∂ν n,
        eLpNorm (fun x => g (x-t)-g x) p volume ≤ ε := by
      filter_upwards [hs n] with t ht
      exact (hnear ((Metric.ball_subset_ball hn.le) ht)).le
    have hm : Measurable (Function.uncurry (fun x t : Euc d => g (x-t)-g x)) :=
      (hgm.comp (measurable_fst.sub measurable_snd)).sub (hgm.comp measurable_fst)
    exact (mo_probability_average_eLpNorm_le (μ := volume)
      (ν := ν n) hp hpt (fun x t => g (x-t)-g x) hm ε hbound).trans_lt hεb

noncomputable def sobolevBumpProbability (d : ℕ) (n : ℕ) : Measure (Euc d) :=
  (volume : Measure (Euc d)).withDensity
    (fun t => ENNReal.ofReal ((sobolevBump (d := d) n).normed volume t))

theorem sobolevBumpProbability_isProbability (d n : ℕ) :
    IsProbabilityMeasure (sobolevBumpProbability d n) := by
  constructor
  unfold sobolevBumpProbability
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((sobolevBump (d := d) n).integrable_normed (μ := volume))
    (Eventually.of_forall (fun t => (sobolevBump (d := d) n).nonneg_normed t))]
  rw [(sobolevBump (d := d) n).integral_normed]
  simp

theorem sobolevBumpProbability_support (d n : ℕ) :
    ∀ᵐ t ∂sobolevBumpProbability d n,
      t ∈ Metric.ball 0 (sobolevBump (d := d) n).rOut := by
  unfold sobolevBumpProbability
  apply (ae_withDensity_iff ((sobolevBump (d := d) n).continuous_normed
    (μ := volume)).measurable.ennreal_ofReal).mpr
  filter_upwards with t ht
  have hn : (sobolevBump (d := d) n).normed volume t ≠ 0 := by
    intro hz
    exact ht (by rw [hz]; simp)
  have hm : t ∈ Function.support ((sobolevBump (d := d) n).normed volume) := hn
  rwa [(sobolevBump (d := d) n).support_normed_eq (μ := volume)] at hm

theorem mo_normalized_bump_difference_tendsto {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (g : Euc d → ℝ) (hg : MemLp g p volume) (hgm : Measurable g) :
    Tendsto (fun n => eLpNorm (fun x =>
      ∫ t, g (x-t)-g x ∂sobolevBumpProbability d n) p volume) atTop (𝓝 0) :=
  mo_probability_translation_error_tendsto hp hpt g hg hgm
    (sobolevBumpProbability d) (sobolevBumpProbability_isProbability d)
    (fun n => (sobolevBump (d := d) n).rOut)
    (sobolevBump_radius_tendsto (d := d)) (sobolevBumpProbability_support d)

#print axioms mo_translate_error_tendsto
#print axioms mo_probability_translation_error_tendsto
#print axioms mo_normalized_bump_difference_tendsto
end OMA.S_mo_152672.Spine
