import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Poisson

/-! Local order, identification of the fibers and the Poisson weak limit.
Adapted from AHVRPrimeZeros, AHVRPrimeIdentification and AHVRPrimeResponse.
A nonzero value at 2 suffices for finiteness of the analytic order. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction.HeatLink
variable {q : ℕ} [NeZero q]

theorem order_finite_from_two (χ : DirichletCharacter ℂ q)
    (hn : Character.completion χ 2 ≠ 0) (z : ℂ) :
    analyticOrderAt (Character.completion χ) z ≠ ⊤ := by
  intro hz
  have ha : AnalyticOnNhd ℂ (Character.completion χ) univ :=
    fun s _ => (Character.completion_differentiable χ).analyticAt s
  have h := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) (analyticOrderAt_eq_top.mp hz)
  exact hn (h (mem_univ 2))

theorem scaled_logDeriv_tendsto
    (F : ℂ → ℂ) (z : ℂ) (hF : AnalyticAt ℂ F z) (hfinite : analyticOrderAt F z ≠ ⊤) :
    Tendsto (fun w : ℂ => (w - z) * logDeriv F w) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt F z : ℂ)) := by
  let m := analyticOrderNatAt F z
  obtain ⟨g, hg, hg0, heq⟩ := hF.analyticOrderAt_ne_top.mp hfinite
  have hfac : F =ᶠ[𝓝 z] fun w : ℂ => (w - z) ^ m * g w := by
    simpa only [smul_eq_mul, m] using heq
  have hgcont : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt hg0
  have hcont : ContinuousAt
      (fun w : ℂ => (m : ℂ) + (w - z) * logDeriv g w) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hgcont)
  have hlim : Tendsto (fun w : ℂ => (m : ℂ) + (w - z) * logDeriv g w)
      (𝓝[≠] z) (𝓝 (m : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using hcont.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
  apply hlim.congr'
  filter_upwards [(logDeriv_congr_nhds hfac).filter_mono nhdsWithin_le_nhds,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ)] with w hw hgw hgwn hne
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr (show w ≠ z from hne)
  have hbase : HasDerivAt (fun u : ℂ => u - z) 1 w := (hasDerivAt_id w).sub_const z
  have hpow : DifferentiableAt ℂ (fun u : ℂ => (u - z) ^ m) w :=
    hbase.differentiableAt.pow m
  have hlogbase : logDeriv (fun u : ℂ => u - z) w = 1 / (w - z) := by
    rw [logDeriv_apply, hbase.deriv]
  rw [hw, logDeriv_mul (f := fun u : ℂ => (u - z) ^ m) (g := g) w
    (pow_ne_zero m hwz) hgwn hpow hgw.differentiableAt,
    logDeriv_fun_pow hbase.differentiableAt m, hlogbase]
  field_simp [hwz] <;> ring

/-- A single horizontal residue determines the actual ordinate multiplicity
and vanishes at heights which are not zeros. -/
theorem scaled_at_line (χ : DirichletCharacter ℂ q) (hn : Character.completion χ 2 ≠ 0)
    (t : ℝ) :
    Tendsto (fun a : ℝ => a * (characterResponse χ (chart a t)).re)
      (𝓝[>] 0) (𝓝 (multiplicity χ t : ℝ)) := by
  let z := criticalPoint t
  have hc : Continuous (fun a : ℝ => z + (a : ℂ)) :=
    continuous_const.add Complex.continuous_ofReal
  have hpath : Tendsto (fun a : ℝ => z + (a : ℂ)) (𝓝[>] 0) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with a ha
      change z + (a : ℂ) ≠ z
      simpa using (Complex.ofReal_ne_zero.mpr (show 0 < a from ha).ne')
  have hh := (scaled_logDeriv_tendsto (Character.completion χ) z
    ((Character.completion_differentiable χ).analyticAt z)
    (order_finite_from_two χ hn z)).comp hpath
  have hre := (Complex.continuous_re.tendsto _).comp hh
  simpa [Function.comp_def, z, chart_eq_criticalPoint_add, characterResponse, logDeriv_apply,
    multiplicity, Complex.mul_re] using hre


section Fibers
variable {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}

private theorem testSpectrumSummable (h : PoissonIdentity χ γ) (f : C_c(ℝ, ℝ)) :
    Summable (fun i => f (γ i)) := by
  let g (t : ℝ) := ‖f t‖ * (1 + t^2)
  have hg : Continuous g := f.continuous.norm.mul (by fun_prop)
  have hc : HasCompactSupport g := f.hasCompactSupport.norm.mul_right
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  apply ((spectrum_summable_of_poisson h).mul_left M).of_norm_bounded
  intro i
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity : 0 < 1 + (γ i)^2)]
  exact (le_abs_self (g (γ i))).trans (hM _)

/-- Pushforward of the occurrence counting measure agrees on every compactly
supported continuous test with the intrinsic analytic multiplicity statistic. -/
theorem spectrum_of_poisson (h : PoissonIdentity χ γ) (hn : Character.completion χ 2 ≠ 0) (f : C_c(ℝ, ℝ)) :
    (∑' i, f (γ i)) = zeroStatistic χ f := by
  classical
  rw [zeroStatistic, ← ((testSpectrumSummable h f).hasSum.tsum_fiberwise γ).tsum_eq]
  apply tsum_congr
  intro t
  have hm := tendsto_nhds_unique (scaled_at_line χ hn t) (poisson_fiber_tendsto h t)
  rw [hm, ← tsum_mul_right]
  refine (tsum_subtype (γ ⁻¹' {t}) (fun i : ι => f (γ i))).trans ?_
  apply tsum_congr
  intro i
  by_cases hi : γ i = t <;> simp [Set.indicator, hi]


end Fibers

theorem boundary_of_poisson (χ : DirichletCharacter ℂ q)
    {ι : Type} {γ : ι → ℝ} (hp : PoissonIdentity χ γ)
    (hn : Character.completion χ 2 ≠ 0) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (exactResponse χ X) f) atTop
      (𝓝 (zeroStatistic χ f)) := by
  have h := poisson_spectrum_weak_limit γ (spectrum_summable_of_poisson hp) (f : ℝ → ℝ)
    f.continuous f.hasCompactSupport width_tendsto_zero width_eventually_pos
  rw [spectrum_of_poisson hp hn f] at h
  apply h.congr'
  filter_upwards [width_eventually_pos] with X hX
  unfold weightedStatistic
  apply congrArg (fun z : ℝ => Real.pi⁻¹ * z)
  apply integral_congr_ae
  filter_upwards with t
  exact congrArg (fun y : ℝ => f t * y)
    ((hp t (width X) hX).tsum_eq)


end AHVR.PrimeReconstruction.HeatLink

end
