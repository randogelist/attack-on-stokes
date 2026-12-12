import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMTelescope

/-!
Continue along the horizontal line at the target height. To the left of
the line of absolute convergence the distance hypothesis excludes real
arguments, so this path misses the pole at 1.
-/

noncomputable section
namespace BKQ
open Filter Set
open scoped Topology

private def emDomain : Set ℂ := {w : ℂ | -2 < w.re} ∩ {1}ᶜ

private theorem emDomain_open : IsOpen emDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isClosed_singleton.isOpen_compl

private def emRemainder (w : ℂ) : ℂ :=
  -(emRising w 12 / ((12 : ℕ).factorial : ℂ)) * emIntegral w

private theorem emLeft_analytic :
    AnalyticOnNhd ℂ (fun w => riemannZeta w - diskEM w) emDomain := by
  have hd : DifferentiableOn ℂ diskEM emDomain := by
    intro w hw
    have hn : w - 1 ≠ 0 := sub_ne_zero.mpr hw.2
    exact (diskEM_diff w hn).differentiableWithinAt
  intro w hw
  exact (analyticOn_riemannZeta w hw.2).sub (hd.analyticOnNhd emDomain_open w hw)

private theorem emRight_analytic : AnalyticOnNhd ℂ emRemainder emDomain := by
  refine DifferentiableOn.analyticOnNhd ?_ emDomain_open
  intro w hw
  have hi := emIntegral_diff w hw.1
  have hp : DifferentiableAt ℂ (fun z => -(emRising z 12 / ((12 : ℕ).factorial : ℂ))) w := by
    unfold emRising
    fun_prop
  exact (hp.mul hi).differentiableWithinAt

theorem em12Identity : EM12Identity := by
  intro w hw hd
  by_cases hr : 1 < w.re
  · exact emAt_right w hr
  have him : w.im ≠ 0 := by
    intro he
    have hb := hd.trans (Complex.norm_le_abs_re_add_abs_im (w - 1))
    rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, he, sub_zero,
      abs_zero, add_zero, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hr))] at hb
    linarith
  let s := {z : ℂ | -2 < z.re} ∩ {z : ℂ | z.im = w.im}
  have hc : Convex ℝ s :=
    (convex_halfSpace_re_gt (-2)).inter
      (convex_hyperplane (f := Complex.im) (.mk Complex.add_im Complex.smul_im) w.im)
  have hsub : s ⊆ emDomain := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change z ≠ 1
    intro he
    exact him (hz.2.symm.trans (congrArg Complex.im he))
  let a : ℂ := ⟨2, w.im⟩
  have ha : a ∈ s := ⟨by change (-2 : ℝ) < 2; norm_num, rfl⟩
  have heq : (fun z => riemannZeta z - diskEM z) =ᶠ[𝓝 a] emRemainder := by
    have hn : ∀ᶠ z in 𝓝 a, 1 < z.re :=
      (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (1 : ℝ)))
        Complex.continuous_re).mem_nhds (by change (1 : ℝ) < 2; norm_num)
    filter_upwards [hn] with z hz
    exact emAt_right z hz
  have hline := (emLeft_analytic.mono hsub).eqOn_of_preconnected_of_eventuallyEq
    (emRight_analytic.mono hsub) hc.isPreconnected ha heq
  have hw' : w ∈ s := ⟨by change -2 < w.re; linarith, rfl⟩
  exact hline hw'

theorem em12Estimate : EM12Estimate := em12Estimate_of_identity em12Identity

end BKQ
end
