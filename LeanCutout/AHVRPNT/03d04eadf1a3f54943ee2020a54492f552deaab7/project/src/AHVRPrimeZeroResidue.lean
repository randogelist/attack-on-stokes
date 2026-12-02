import AHVRPrimeMultiplicity
import AHVRChart
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.LogDerivEqOrderDivAddAnalytic

/-! The horizontal residue of the character response recovers the ordinate multiplicity. -/

noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

/-- Near an isolated zero, the scaled logarithmic derivative tends to its
analytic order. The regular factor of the analytic function contributes zero. -/
private theorem scaled_logDeriv_tendsto
    (F : ℂ → ℂ) (z : ℂ) (hF : AnalyticAt ℂ F z) (hfinite : analyticOrderAt F z ≠ ⊤) :
    Tendsto (fun w : ℂ => (w - z) * logDeriv F w) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt F z : ℂ)) := by
  obtain ⟨g, hg, hlocal⟩ := GlobalTheory.logDeriv_eq_order_div_add_analytic F z hF
    (fun h => hfinite (analyticOrderAt_eq_top.mpr h))
  have hcont : ContinuousAt (fun w : ℂ => (analyticOrderNatAt F z : ℂ) + (w - z) * g w) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt)
  apply (show Tendsto _ (𝓝[≠] z) (𝓝 (analyticOrderNatAt F z : ℂ)) from by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)).congr'
  filter_upwards [hlocal, self_mem_nhdsWithin] with w hw hne
  rw [logDeriv_apply, hw.2]
  field_simp [sub_ne_zero.mpr (show w ≠ z from hne)] <;> ring

theorem chart_eq_criticalPoint_add (a t : ℝ) :
    chart a t = criticalPoint t + (a : ℂ) := by
  apply Complex.ext <;> simp [chart, criticalPoint, Complex.mul_re, Complex.mul_im]

/-- A single horizontal residue determines the actual ordinate multiplicity
and vanishes at heights which are not zeros. -/
theorem characterResponse_scaled_tendsto (χ : DirichletCharacter ℂ q) (t : ℝ) :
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
    (completion_order_finite χ z)).comp hpath
  have hre := (Complex.continuous_re.tendsto _).comp hh
  simpa [Function.comp_def, z, chart_eq_criticalPoint_add, characterResponse, logDeriv_apply,
    multiplicity, Complex.mul_re] using hre

end AHVR.PrimeReconstruction
