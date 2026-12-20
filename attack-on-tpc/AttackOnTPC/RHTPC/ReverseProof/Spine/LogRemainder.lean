import AttackOnTPC.RHTPC.ReverseProof.Spine.MellinGerm
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Regularize the logarithmic derivative, including at zeta zeros

The residue calculation is independent of the prime discrepancy. The
remaining identity concerns a holomorphic remainder and Taylor germs
at centers in the domain of absolute convergence.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology DirichletCharacter

namespace AttackOnTPC.RHTPC

/-- Entire continuation of (s-1) ζ(s), including at 1. -/
def zetaRegular : ℂ → ℂ := LFunctionTrivChar₁ 1

theorem zetaRegular_analytic (s : ℂ) : AnalyticAt ℂ zetaRegular s :=
  (differentiable_LFunctionTrivChar₁ 1).analyticAt s

theorem zetaRegular_one : zetaRegular 1 ≠ 0 :=
  LFunctionTrivChar₁_apply_one_ne_zero 1

theorem zetaRegular_zero_iff {s : ℂ} (hs : 1/2 < s.re) :
    zetaRegular s = 0 ↔ s ∈ rightZeros := by
  by_cases he : s = 1
  · subst s
    exact iff_of_false zetaRegular_one (fun h => h.2.1 rfl)
  · have hreg : zetaRegular s = (s-1) * riemannZeta s := by
      rw [zetaRegular, LFunctionTrivChar₁, Function.update_of_ne he,
        LFunctionTrivChar, LFunction_modOne_eq]
    rw [hreg]
    exact ⟨fun h => ⟨hs,he,(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he)⟩,
      fun h => by rw [h.2.2,mul_zero]⟩

private theorem regular_factor (w : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g w ≠ 0 ∧
      zetaRegular =ᶠ[𝓝 w] fun u => (u-w)^analyticOrderNatAt zetaRegular w * g u := by
  have hn : analyticOrderAt zetaRegular w ≠ ⊤ := by
    intro ht
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w zetaRegular_analytic).mp ht
    exact zetaRegular_one (congrFun hz 1)
  simpa only [smul_eq_mul] using
    (zetaRegular_analytic w).analyticOrderAt_ne_top.mp hn

private theorem log_shift (w u : ℂ) (n : ℕ) :
    logDeriv (fun z : ℂ => (z-w)^n) u = (n:ℂ) / (u-w) := by
  have hd : HasDerivAt (fun z : ℂ => z-w) 1 u := (hasDerivAt_id' u).sub_const w
  rw [logDeriv_fun_pow hd.differentiableAt n, logDeriv_apply, hd.deriv]
  simp only [div_eq_mul_inv, one_mul]

/-- At each zero replace the point value of the logarithmic derivative
by the value of the logarithmic derivative of its nonvanishing factor. -/
theorem regular_log_parts :
    ∃ L : ℂ → ℂ, (∀ u : ℂ, zetaRegular u ≠ 0 → L u = logDeriv zetaRegular u) ∧
      ∀ w : ℂ, (zetaRegular w = 0 → analyticOrderNatAt zetaRegular w ≠ 0) ∧
        AnalyticAt ℂ (fun u => L u - (analyticOrderNatAt zetaRegular w : ℂ) / (u-w)) w := by
  classical
  choose g ha hne he using regular_factor
  let L : ℂ → ℂ := fun u => if zetaRegular u = 0 then logDeriv (g u) u
                             else logDeriv zetaRegular u
  have hL (u : ℂ) (hu : zetaRegular u ≠ 0) : L u = logDeriv zetaRegular u := if_neg hu
  refine ⟨L,hL,fun w => ?_⟩
  let n := analyticOrderNatAt zetaRegular w
  have hw : zetaRegular w = (w-w)^n * g w w := (he w).eq_of_nhds
  have hm : zetaRegular w = 0 → n ≠ 0 := by
    intro hz hn
    rw [hz, hn, pow_zero, one_mul] at hw
    exact hne w hw.symm
  refine ⟨hm,?_⟩
  by_cases hz : zetaRegular w = 0
  · have hg : AnalyticAt ℂ (logDeriv (g w)) w := (ha w).deriv.div (ha w) (hne w)
    apply hg.congr
    have he' : zetaRegular =ᶠ[𝓝 w] fun u => (u-w)^n * g w u := he w
    filter_upwards [he', logDeriv_congr_nhds he', (ha w).continuousAt.eventually_ne (hne w),
      (ha w).eventually_analyticAt] with u hu hdu hgu hga
    by_cases huw : u = w
    · subst u
      simp [L,hz]
    · have hp := pow_ne_zero n (sub_ne_zero.mpr huw)
      have hzu : zetaRegular u ≠ 0 := by rw [hu]; exact mul_ne_zero hp hgu
      have hd : DifferentiableAt ℂ (fun z : ℂ => (z-w)^n) u := by fun_prop
      rw [hL u hzu, hdu, logDeriv_mul u hp hgu hd hga.differentiableAt,
        log_shift]
      change _ = (n:ℂ) / (u-w) + _ - (n:ℂ) / (u-w)
      ring
  · have hn : n = 0 := by
      by_contra hn
      rw [sub_self,zero_pow hn,zero_mul] at hw
      exact hz hw
    have hg : AnalyticAt ℂ (logDeriv zetaRegular) w :=
      (zetaRegular_analytic w).deriv.div (zetaRegular_analytic w) hz
    apply hg.congr
    filter_upwards [(zetaRegular_analytic w).continuousAt.eventually_ne hz] with u hu
    change _ = L u - (n:ℂ) / (u-w)
    rw [hL u hu,hn,Nat.cast_zero,zero_div,sub_zero]

/-- Analytic interface proved in RemainderClosure. For J(s) = s(s+1) M(s),
J'(s) + logDeriv ((s-1)ζ(s)) must extend holomorphically to Re s > 1/2.
Only the values on the original germs, all in Re s > 1, are prescribed. -/
def HolomorphicMellinRemainder : Prop :=
  ∃ E : ℂ → ℂ, (∀ w : ℂ, 1/2 < w.re → AnalyticAt ℂ E w) ∧
    PacketGerms (fun w => E w - logDeriv zetaRegular w)

theorem germ_of_holomorphic_remainder (h : HolomorphicMellinRemainder) :
    MellinGermIdentity := by
  obtain ⟨E,hE,hp⟩ := h
  obtain ⟨L,hL,hparts⟩ := regular_log_parts
  refine ⟨fun w => E w - L w,?_,fun w => -(analyticOrderNatAt zetaRegular w : ℂ),?_⟩
  · intro t ht τ
    let s := verticalCenter t τ
    have hs : 1 < s.re := by
      simp only [s,verticalCenter,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      unfold poleCenter
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    have hn : zetaRegular s ≠ 0 := by
      intro he
      have hz := (zetaRegular_zero_iff (s := s) (by linarith)).mp he
      exact hs.not_ge (rightZeros_re_le s hz)
    have hcont : ContinuousAt (fun z : ℂ => zetaRegular (s-z)) 0 := by
      have ht' : ContinuousAt zetaRegular (s-0) := (zetaRegular_analytic _).continuousAt
      exact ht'.comp (by fun_prop : ContinuousAt (fun z : ℂ => s-z) 0)
    have hv : ∀ᶠ z : ℂ in 𝓝 0, zetaRegular (s-z) ≠ 0 :=
      hcont.eventually_ne (by simpa only [sub_zero] using hn)
    filter_upwards [hp t ht τ,hv] with z hz hne
    change HasSum _ (-(E (s-z) - L (s-z)))
    rw [hL _ hne]
    exact hz
  · intro w hw
    obtain ⟨hm,hreg⟩ := hparts w
    constructor
    · intro hnot
      have hn := mt (zetaRegular_zero_iff hw).mp hnot
      have ha : AnalyticAt ℂ (logDeriv zetaRegular) w :=
        (zetaRegular_analytic w).deriv.div (zetaRegular_analytic w) hn
      apply ((hE w hw).sub ha).congr
      filter_upwards [(zetaRegular_analytic w).continuousAt.eventually_ne hn] with u hu
      exact congrArg (fun y => E u - y) (hL u hu).symm
    · intro hz
      have hn := hm ((zetaRegular_zero_iff hw).mpr hz)
      refine ⟨neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn), ?_⟩
      apply ((hE w hw).sub hreg).congr
      filter_upwards with u
      simp only [Pi.sub_apply,neg_div]
      ring

theorem mellinRates_of_remainder (h : HolomorphicMellinRemainder) : MellinRates :=
  mellinRates_of_germ (germ_of_holomorphic_remainder h)

end AttackOnTPC.RHTPC
