import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Reconstruction

/-! The holomorphic part of A21 excludes every pole, even a multiple one.
No weak-limit conclusion is needed in this direction. -/

noncomputable section
open Filter Set OverflowResidueRH
open scoped Topology

namespace AHVR.PrimeReconstruction.HeatLink

private theorem product_identity {D : ℂ → ℂ}
    (hd : DifferentiableOn ℂ D responseHalfPlane)
    (he : EulerNormalizedPrimeLimit unitChar D) :
    EqOn (fun s => D s * Character.completion unitChar s)
      (deriv (Character.completion unitChar)) responseHalfPlane := by
  have ho : IsOpen responseHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hf := Character.completion_differentiable unitChar
  have hp : AnalyticOnNhd ℂ (fun s => D s * Character.completion unitChar s)
      responseHalfPlane :=
    fun s hs => ((hd.analyticOnNhd ho) s hs).mul (hf.analyticAt s)
  have hg : AnalyticOnNhd ℂ (deriv (Character.completion unitChar)) responseHalfPlane :=
    fun s _ => (hf.analyticAt s).deriv
  have h2 : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by norm_num
  apply hp.eqOn_of_preconnected_of_eventuallyEq hg
    (_root_.convex_halfSpace_re_gt (1/2 : ℝ)).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num [responseHalfPlane])
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2] with z hz
  have hval : D z = characterResponse unitChar z :=
    tendsto_nhds_unique (he z hz) (euler_value z hz)
  have hn : Character.completion unitChar z ≠ 0 := by
    rw [completion_eq]
    exact PrimeRadialHeatIsometry.PrincipalBridge.xi_euler_nonzero hz
  rw [hval, characterResponse, div_mul_cancel₀ _ hn]

theorem right_of_germ {D : ℂ → ℂ} (hd : DifferentiableOn ℂ D responseHalfPlane)
    (he : EulerNormalizedPrimeLimit unitChar D) : RightXi := by
  intro z hz hzero
  let F := Character.completion unitChar
  have hzF : F z = 0 := by
    change Character.completion unitChar z = 0
    rw [completion_eq, hzero]
  have ho : IsOpen responseHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hm : z ∈ responseHalfPlane := hz
  have hf : AnalyticAt ℂ F z := (Character.completion_differentiable unitChar).analyticAt z
  have hfin : analyticOrderAt F z ≠ ⊤ := order_finite_from_two unitChar completion_two z
  obtain ⟨g, hg, hg0, heq⟩ := hf.analyticOrderAt_ne_top.mp hfin
  have hfac : F =ᶠ[𝓝 z] fun w : ℂ => (w-z) ^ analyticOrderNatAt F z * g w := by
    simpa only [smul_eq_mul] using heq
  have hpath : (fun w : ℂ => (w-z) * logDeriv F w) =ᶠ[𝓝[≠] z]
      (fun w => (w-z) * D w) := by
    filter_upwards [hfac.filter_mono nhdsWithin_le_nhds,
      (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
      nhdsWithin_le_nhds (ho.mem_nhds hm),
      eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ)] with w hw hg' hwD hwz
    have hn : F w ≠ 0 := by
      rw [hw]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (show w ≠ z from hwz))) hg'
    have hprod : D w * F w = deriv F w := product_identity hd he hwD
    rw [logDeriv_apply, ← hprod, mul_div_cancel_right₀ _ hn]
  have hlim := (scaled_logDeriv_tendsto F z hf hfin).congr' hpath
  have hc : ContinuousAt (fun w : ℂ => (w-z) * D w) z :=
    (continuousAt_id.sub continuousAt_const).mul
      ((hd.analyticOnNhd ho) z hm).continuousAt
  have hlim0 : Tendsto (fun w : ℂ => (w-z) * D w) (𝓝[≠] z) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
  have horder : analyticOrderNatAt F z = 0 := by
    exact_mod_cast tendsto_nhds_unique hlim hlim0
  apply (hf.analyticOrderAt_ne_zero.mpr hzF)
  rw [← Nat.cast_analyticOrderNatAt hfin, horder] <;> simp

theorem right_of_a21 (h : ContinuedPrimeReconstruction unitChar) : RightXi := by
  obtain ⟨_, hd, he, _, _⟩ := h
  exact right_of_germ hd he

theorem principal_iff_right : PrincipalPair ↔ RightXi :=
  ⟨fun h => right_of_a21 h.1, pair_of_right⟩

end AHVR.PrimeReconstruction.HeatLink

end
