import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Profile
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The first Taylor coefficient is obtained from the regular part of zeta
at one. The pole cancels in the difference quotient on the punctured disk. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter OverflowResidueRH
open scoped Topology

private theorem slope_halfplane {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    ((s - 1) / s)⁻¹ * (diskProfile ((s - 1) / s) - 1) = riemannZeta₀ s - 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos (show 0 < s.re by linarith only [hs])
  rw [diskProfile_eq hs, profile, entireRiemannXi_eq_completedRiemannZeta hs0 hs1,
    completedRiemannZeta_eq_GammaReal_mul_riemannZeta hs0 hg,
    riemannZeta_eq_inv_sub_add hs1]
  field_simp [hs0, sub_ne_zero.mpr hs1, hg] <;> ring

theorem diskProfile_slope {z : ℂ} (hz : ‖z‖ < 1) (hne : z ≠ 0) :
    z⁻¹ * (diskProfile z - 1) = riemannZeta₀ (cayley z) - 1 := by
  obtain ⟨hs, he⟩ := cayley_on_disk hz
  have hs1 : cayley z ≠ 1 := by
    intro h
    rw [h, sub_self, zero_div] at he
    exact hne he.symm
  simpa only [he] using slope_halfplane hs hs1

theorem baseCoeff_one : baseCoeff 1 = ((Real.eulerMascheroniConstant - 1 : ℝ) : ℂ) := by
  have hsub : ContinuousAt (fun z : ℂ => 1 - z) 0 := continuousAt_const.sub continuousAt_id
  have hc : ContinuousAt cayley (0 : ℂ) := hsub.inv₀ (by simp)
  have ht : ContinuousAt (fun z : ℂ => riemannZeta₀ (cayley z) - 1) 0 :=
    ((differentiable_riemannZeta₀ (cayley 0)).continuousAt.comp hc).sub continuousAt_const
  have hlim : Tendsto (fun z : ℂ => riemannZeta₀ (cayley z) - 1) (𝓝[≠] 0)
      (𝓝 ((Real.eulerMascheroniConstant - 1 : ℝ) : ℂ)) := by
    simpa only [show cayley 0 = 1 by simp [cayley], riemannZeta₀_one,
      Complex.ofReal_sub, Complex.ofReal_one] using ht.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
  have hzero : diskProfile 0 = 1 := by
    simpa [baseCoeff] using baseCoeff_zero
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hd : HasDerivAt diskProfile ((Real.eulerMascheroniConstant - 1 : ℝ) : ℂ) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply hlim.congr'
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with z hz hne
    simpa only [zero_add, smul_eq_mul, hzero] using
      (diskProfile_slope hz (show z ≠ 0 from hne)).symm
  simpa [baseCoeff, iteratedDeriv_one] using hd.deriv

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
