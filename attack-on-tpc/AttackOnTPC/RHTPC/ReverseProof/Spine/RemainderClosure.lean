import AttackOnTPC.RHTPC.ReverseProof.Spine.LogRemainder
import AttackOnTPC.RHTPC.ReverseProof.Spine.RankBridge
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# A holomorphic remainder for the reverse implication

After two Abel steps, differentiating leaves an entire regularized zeta
term, the L-series of higher prime powers, and the derivative of the
Abel correction. All three are holomorphic on the open half-plane.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology DirichletCharacter

namespace AttackOnTPC.RHTPC

def mellinRemainder (s : ℂ) : ℂ :=
  1 - riemannZeta₀ s - LSeries higherMangoldt s - deriv rankCorrection s

theorem mellinRemainder_analytic {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ mellinRemainder s := by
  have hc : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) s := analyticAt_const
  have hd := (rankCorrection_analytic (s := s) (by linarith)).deriv
  exact ((hc.sub (differentiable_riemannZeta₀.analyticAt s)).sub
    (higher_analytic hs)).sub hd

theorem regular_log_right {s : ℂ} (hs : 1 < s.re) :
    logDeriv zetaRegular s = (s-1)⁻¹ + logDeriv riemannZeta s := by
  have hs1 : s ≠ 1 := by
    intro he
    rw [he,Complex.one_re] at hs
    exact lt_irrefl _ hs
  have he : zetaRegular =ᶠ[𝓝 s] (fun w : ℂ => (w-1) * riemannZeta w) := by
    filter_upwards [eventually_ne_nhds hs1] with w hw
    rw [zetaRegular,LFunctionTrivChar₁,Function.update_of_ne hw,
      LFunctionTrivChar,LFunction_modOne_eq]
  have hid : HasDerivAt (fun w : ℂ => w-1) 1 s := (hasDerivAt_id' s).sub_const 1
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_mul (f := fun w : ℂ => w-1) (g := riemannZeta) s
      (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_lt_re hs)
      hid.differentiableAt (differentiableAt_riemannZeta hs1),
    logDeriv_apply (fun w : ℂ => w-1),hid.deriv,one_div]

theorem rankJ_derivative {s : ℂ} (hs : 1 < s.re) :
    deriv rankJ s = mellinRemainder s - logDeriv zetaRegular s := by
  have hs1 : s ≠ 1 := by
    intro he
    rw [he,Complex.one_re] at hs
    exact lt_irrefl _ hs
  have he : rankJ =ᶠ[𝓝 s] (fun w : ℂ => LSeries primeMain w - rankCorrection w) := by
    filter_upwards [(tendsto_order.1 (Complex.continuous_re.tendsto s)).1 1 hs] with w hw
    exact rankJ_eq hw
  have hp := (LSeries_hasDerivAt (f := primeMain) (s := s)
    (primeMain_abscissa.trans_lt (by exact_mod_cast hs))).differentiableAt
  have hd := (rankCorrection_analytic (zero_lt_one.trans hs)).differentiableAt
  rw [he.deriv.eq_of_nhds,deriv_fun_sub hp hd,primeMain_derivative hs,
    regular_log_right hs,riemannZeta_eq_inv_sub_add hs1,mellinRemainder]
  ring

theorem holomorphicMellinRemainder : HolomorphicMellinRemainder := by
  refine ⟨mellinRemainder,fun _ hs => mellinRemainder_analytic hs,?_⟩
  intro t ht τ
  let s := verticalCenter t τ
  have hs : 1 < s.re := by
    have hre : s.re = poleCenter t := by simp [s,verticalCenter]
    rw [hre]
    unfold poleCenter
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hc : Continuous (fun z : ℂ => (s-z).re) := by fun_prop
  have hright : ∀ᶠ z : ℂ in 𝓝 0, 1 < (s-z).re := by
    exact (tendsto_order.1 (hc.tendsto 0)).1 1 (by simpa only [sub_zero] using hs)
  filter_upwards [packetGerms_rankJ t ht τ,hright] with z hz hright'
  rw [rankJ_derivative hright'] at hz
  exact hz

theorem reverse_mellinRates : MellinRates :=
  mellinRates_of_remainder holomorphicMellinRemainder

end AttackOnTPC.RHTPC
