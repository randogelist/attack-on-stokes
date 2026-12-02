import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import QFASafeH1Restart.RelativeTransport

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Set MeasureTheory QFA.Representation
open scoped Topology

/-- Smooth compactly supported solenoidal spatial tests on the physical space. -/
structure SpatialMomentumTest where
  value : Space → Space
  smooth : ContDiff ℝ ∞ value
  compact_support : HasCompactSupport value
  solenoidal : ∀ x : Space,
    (∑ j : Fin 3, (fderiv ℝ value x (coordinateVector j)) j) = 0

namespace SpatialMomentumTest

variable (f : SpatialMomentumTest) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hp : tsupport χ ⊆ Ioi 0)

/-- Tensoring with a positive-time scalar test preserves the divergence constraint. -/
noncomputable def timeTest : MomentumTest := by
  let v : ℝ × Space → Space := fun z => χ z.1 • f.value z.2
  have hs : tsupport v ⊆ (tsupport χ) ×ˢ (tsupport f.value) := by
    apply closure_minimal _ ((isClosed_tsupport χ).prod (isClosed_tsupport f.value))
    intro z hz
    change χ z.1 • f.value z.2 ≠ 0 at hz
    exact ⟨subset_tsupport χ (by intro h; exact hz (by simp [h])),
      subset_tsupport f.value (by intro h; exact hz (by simp [h]))⟩
  refine ⟨v, (hχ.comp contDiff_fst).smul (f.smooth.comp contDiff_snd),
    (hc.prod f.compact_support).of_isClosed_subset (isClosed_tsupport v) hs,
    fun z hz => hp (hs hz).1, ?_⟩
  intro t x
  change (∑ j : Fin 3, (fderiv ℝ (χ t • f.value) x (coordinateVector j)) j) = 0
  rw [fderiv_const_smul (f.smooth.differentiable (by simp) x)]
  simpa only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, f.solenoidal, mul_zero]

noncomputable def pairing (u : Velocity) (t : ℝ) : ℝ :=
  ∫ x : Space, inner ℝ (u t x) (f.value x)

noncomputable def convection (u : Velocity) (t : ℝ) : ℝ :=
  ∫ x : Space, ∑ j : Fin 3, (u t x) j *
    inner ℝ (u t x) (fderiv ℝ f.value x (coordinateVector j))

noncomputable def dissipation (G : WeakGradient) (t : ℝ) : ℝ :=
  ∫ x : Space, ∑ j : Fin 3, inner ℝ (G t j x) (fderiv ℝ f.value x (coordinateVector j))

private theorem time_slice (u : Velocity) (t : ℝ) :
    (∫ x : Space, momentumTimeIntegrand u (f.timeTest χ hχ hc hp) t x) =
      deriv χ t * f.pairing u t := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change inner ℝ (u t x) (fderiv ℝ (fun r : ℝ => χ r • f.value x) t 1) = _
  rw [fderiv_apply_one_eq_deriv,
    ((hχ.differentiable (by simp) t).hasDerivAt.smul_const (f.value x)).deriv,
    real_inner_smul_right]

private theorem convection_slice (u : Velocity) (t : ℝ) :
    (∫ x : Space, momentumConvectionIntegrand u (f.timeTest χ hχ hc hp) t x) =
      χ t * f.convection u t := by
  unfold convection
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change (∑ j : Fin 3, (u t x) j * inner ℝ (u t x)
    (fderiv ℝ (χ t • f.value) x (coordinateVector j))) = _
  rw [fderiv_const_smul (f.smooth.differentiable (by simp) x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_right]
  ring

private theorem dissipation_slice (G : WeakGradient) (t : ℝ) :
    (∫ x : Space, momentumDissipationIntegrand G (f.timeTest χ hχ hc hp) t x) =
      χ t * f.dissipation G t := by
  unfold dissipation
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change (∑ j : Fin 3, inner ℝ (G t j x)
    (fderiv ℝ (χ t • f.value) x (coordinateVector j))) = _
  rw [fderiv_const_smul (f.smooth.differentiable (by simp) x), Finset.mul_sum]
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_right]

end SpatialMomentumTest

/-- For every spatial test the weak time derivative of its velocity pairing is
the convection pairing minus the viscosity times the gradient pairing. -/
theorem WeakMomentum.tested_time_derivative {ν : ℝ} {u : Velocity} {G : WeakGradient}
    (h : WeakMomentum ν u G) (f : SpatialMomentumTest)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hp : tsupport χ ⊆ Ioi 0) :
    (∫ t in Ioi (0 : ℝ), deriv χ t * f.pairing u t) =
      -(∫ t in Ioi (0 : ℝ), χ t * (f.convection u t - ν * f.dissipation G t)) := by
  have hi := h.time_integrability (f.timeTest χ hχ hc hp)
  have he := h.equation (f.timeTest χ hχ hc hp)
  simp_rw [f.time_slice, f.convection_slice, f.dissipation_slice] at hi he
  have split : (fun t => χ t * (f.convection u t - ν * f.dissipation G t)) =
      (fun t => χ t * f.convection u t - ν * (χ t * f.dissipation G t)) := by
    funext t
    ring
  rw [split]
  rw [integral_sub hi.2.1 (hi.2.2.const_mul ν), integral_const_mul]
  linarith

/-- Weak continuity gives the actual continuous representative of the spatial
momentum pairing, including at the initial time. -/
theorem LerayHopf.continuousOn_test_pairing {ν : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (h : LerayHopf ν a u G) (f : SpatialMomentumTest) :
    ContinuousOn (f.pairing u) (Ici 0) := by
  have hf : MemLp f.value 2 (volume : Measure Space) :=
    f.smooth.continuous.memLp_of_hasCompactSupport f.compact_support
  apply (h.weak_continuity (hf.toLp f.value)).congr
  intro t _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- On every compact interval of positive times the two spatial flux pairings
are integrable individually. -/
theorem WeakMomentum.locallyIntegrableOn_test_flux {ν : ℝ} {u : Velocity} {G : WeakGradient}
    (h : WeakMomentum ν u G) (f : SpatialMomentumTest) :
    LocallyIntegrableOn (f.convection u) (Ioi 0) volume ∧
      LocallyIntegrableOn (f.dissipation G) (Ioi 0) volume := by
  suffices H : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableAtFilter (f.convection u) (𝓝[Ioi 0] t) volume ∧
      IntegrableAtFilter (f.dissipation G) (𝓝[Ioi 0] t) volume from
    ⟨fun t ht => (H t ht).1, fun t ht => (H t ht).2⟩
  intro t ht
  change 0 < t at ht
  let b : ContDiffBump t := ⟨t/4, t/2, by positivity, by linarith⟩
  have hb : tsupport (b : ℝ → ℝ) ⊆ Ioi 0 := by
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have := (abs_le.mp hx).1
    change -(t / 2) ≤ x - t at this
    exact show 0 < x by linarith
  have hi := h.time_integrability (f.timeTest b b.contDiff b.hasCompactSupport hb)
  simp_rw [f.time_slice, f.convection_slice, f.dissipation_slice] at hi
  let U := Metric.ball t b.rIn
  have hU : U ⊆ Ioi 0 := fun x hx =>
    hb (by rw [b.tsupport_eq]; exact Metric.closedBall_subset_closedBall
      b.rIn_lt_rOut.le (Metric.ball_subset_closedBall hx))
  have h1 : ∀ x ∈ U, b x = 1 := fun _ hx => b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hn : U ∈ 𝓝[Ioi 0] t := nhdsWithin_le_nhds (Metric.ball_mem_nhds t b.rIn_pos)
  have localize (g : ℝ → ℝ) (hg : IntegrableOn (fun x => b x * g x) (Ioi 0) volume) :
      IntegrableAtFilter g (𝓝[Ioi 0] t) volume :=
    ⟨U, hn, (hg.mono_set hU).congr_fun (fun x hx => by simp [h1 x hx]) Metric.isOpen_ball.measurableSet⟩
  exact ⟨localize _ hi.2.1, localize _ hi.2.2⟩

/-- A smooth source supported inside a finite positive-time interval with zero
total mass is the derivative of an admissible temporal test. Its primitive
vanishes on both sides of the interval. -/
private theorem window_primitive {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : Function.support g ⊆ Ioo a b)
    (hz : (∫ t in a..b, g t) = 0) :
    let k := fun t => ∫ r in a..t, g r
    ContDiff ℝ ∞ k ∧ deriv k = g ∧ tsupport k ⊆ Icc a b := by
  let k := fun t => ∫ r in a..t, g r
  have hd (x : ℝ) : HasDerivAt k (g x) x := (hg.continuous.integral_hasStrictDerivAt a x).hasDerivAt
  have he : deriv k = g := funext fun x => (hd x).deriv
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he.symm ▸ hg⟩, he, ?_⟩
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change k x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    dsimp [k]
    rw [intervalIntegral.integral_symm]
    have z : (∫ t in x..a, g t) = 0 := by
      calc
        _ = ∫ _ in x..a, (0 : ℝ) := intervalIntegral.integral_congr_Ioo_of_le h.le
          (fun t ht => Classical.byContradiction fun hn => (not_lt_of_ge ht.2.le) (hs hn).1)
        _ = 0 := intervalIntegral.integral_zero
    simp [z]
  · by_contra! h
    apply hx
    dsimp [k]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable a b) (hg.continuous.intervalIntegrable b x), hz, zero_add]
    calc
      _ = ∫ _ in b..x, (0 : ℝ) := intervalIntegral.integral_congr_Ioo_of_le h.le
        (fun t ht => by_contra fun hn => (not_lt_of_ge ht.1.le) (hs hn).2)
      _ = 0 := intervalIntegral.integral_zero

/-- Zero-mean smooth probes compare time averages of the actual weak velocity
using the signed flux, with an explicit finite interval of integration. -/
theorem WeakMomentum.tested_zero_mean {ν : ℝ} {u : Velocity} {G : WeakGradient}
    (h : WeakMomentum ν u G) (f : SpatialMomentumTest) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hs : Function.support g ⊆ Ioo a b) (hz : (∫ t in a..b, g t) = 0) :
    (∫ t in a..b, g t * f.pairing u t) =
      -(∫ t in a..b, (∫ r in a..t, g r) * (f.convection u t - ν * f.dissipation G t)) := by
  let k := fun t => ∫ r in a..t, g r
  obtain ⟨hk, hdk, hsk⟩ := window_primitive hab hg hs hz
  have he := h.tested_time_derivative f k hk
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport k) hsk)
    (fun t ht => ha.trans_le (hsk ht).1)
  change deriv k = g at hdk
  rw [hdk] at he
  have restrictWindow (v : ℝ → ℝ) (hv : ∀ t, t ∉ Ioc a b → v t = 0) :
      (∫ t in Ioi (0 : ℝ), v t) = ∫ t in a..b, v t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => ha.trans ht.1) (fun t ht => hv t ht.2)
  rw [restrictWindow _ (fun t ht => by
        have hzero : g t = 0 := by_contra fun hn => ht ⟨(hs hn).1, (hs hn).2.le⟩
        simp [hzero]),
      restrictWindow _ (fun t ht => by
        by_cases heq : t = a
        · subst t
          simp [k]
        · have hzero : k t = 0 := by
            by_contra hn
            have hi := hsk (subset_tsupport k hn)
            exact ht ⟨lt_of_le_of_ne hi.1 (Ne.symm heq), hi.2⟩
          simp [hzero])] at he
  exact he

private theorem eqOn_Icc_const_of_zero_mean {a b : ℝ} (hab : a < b) (R : ℝ → ℝ)
    (hR : ContinuousOn R (Icc a b))
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.support g ⊆ Ioo a b →
      (∫ t in a..b, g t) = 0 → (∫ t in a..b, g t * R t) = 0) :
    ∃ c : ℝ, EqOn R (fun _ => c) (Icc a b) := by
  let m := (a+b)/2
  let bump : ContDiffBump m := ⟨(b-a)/8, (b-a)/4, by linarith, by linarith⟩
  let w := bump.normed volume
  have hw : ContDiff ℝ ∞ w := bump.contDiff_normed
  have sw : Function.support w ⊆ Ioo a b := by
    intro x hx
    rw [show Function.support w = _ from bump.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hx
    change |x - (a+b)/2| < (b-a)/4 at hx
    obtain ⟨_, _⟩ := abs_lt.mp hx
    constructor <;> linarith
  have win (v : ℝ → ℝ) (hv : Function.support v ⊆ Ioo a b) :
      (∫ t in a..b, v t) = ∫ t, v t := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Classical.byContradiction fun hn => hx ⟨(hv hn).1, (hv hn).2.le⟩
  have iw : (∫ t in a..b, w t) = 1 := (win w sw).trans bump.integral_normed
  let c := ∫ t in a..b, w t * R t
  refine ⟨c, ?_⟩
  have hz : ∀ᵐ t : ℝ, t ∈ Ioo a b → R t - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hR.mono Ioo_subset_Icc_self).sub continuousOn_const).locallyIntegrableOn measurableSet_Ioo)
    intro ψ hψ _ hs
    let d := ∫ t in a..b, ψ t
    let g := fun t => ψ t - d * w t
    have hg : ContDiff ℝ ∞ g := hψ.sub (contDiff_const.mul hw)
    have hψs := (subset_tsupport ψ).trans hs
    have gs : Function.support g ⊆ Ioo a b := by
      intro t ht
      by_contra hn
      have h₁ : ψ t = 0 := Classical.byContradiction fun h => hn (hψs h)
      have h₂ : w t = 0 := Classical.byContradiction fun h => hn (sw h)
      exact ht (by simp [g, h₁, h₂])
    have mass : (∫ t in a..b, g t) = 0 := by
      dsimp [g]
      rw [intervalIntegral.integral_sub (hψ.continuous.intervalIntegrable _ _)
        ((hw.continuous.intervalIntegrable _ _).const_mul d),
        intervalIntegral.integral_const_mul, iw]
      simp [d]
    have eq := h g hg gs mass
    have eq' : (∫ t in a..b, ψ t * R t) - d * c = 0 := by
      dsimp [g] at eq
      simp_rw [sub_mul, mul_assoc] at eq
      rwa [intervalIntegral.integral_sub
        ((hψ.continuous.continuousOn.mul hR).intervalIntegrable_of_Icc hab.le)
        (((hw.continuous.continuousOn.mul hR).intervalIntegrable_of_Icc hab.le).const_mul d),
        intervalIntegral.integral_const_mul] at eq
    change (∫ t, ψ t * (R t - c)) = 0
    rw [← win _ (fun t ht => hψs (fun he => ht (by simp [he])))]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub
      ((hψ.continuous.continuousOn.mul hR).intervalIntegrable_of_Icc hab.le)
      ((hψ.continuous.intervalIntegrable _ _).mul_const c), intervalIntegral.integral_mul_const]
    exact eq'
  apply Measure.eqOn_Icc_of_ae_eq volume hab.ne _ hR continuousOn_const
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (hz.mono fun t ht hm => sub_eq_zero.mp (ht hm))

/-- The actual weak velocity has exact increments against any fixed smooth
compact solenoidal spatial field on every closed positive-time window. -/
theorem LerayHopf.test_pairing_increment {ν : ℝ} {a₀ : SpatialL2}
    {u : Velocity} {G : WeakGradient} (h : LerayHopf ν a₀ u G)
    (f : SpatialMomentumTest) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    f.pairing u b - f.pairing u a =
      ∫ t in a..b, f.convection u t - ν * f.dissipation G t := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let F := fun t => f.convection u t - ν * f.dissipation G t
  let P := fun t => ∫ r in a..t, F r
  let q := f.pairing u
  have hpos : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  obtain ⟨hc, hd⟩ := h.momentum.locallyIntegrableOn_test_flux f
  have hF : IntervalIntegrable F volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
    ((hc.integrableOn_compact_subset hpos isCompact_Icc).sub
      ((hd.integrableOn_compact_subset hpos isCompact_Icc).const_mul ν))
  have hP : AbsolutelyContinuousOnInterval P a b :=
    hF.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hPc : ContinuousOn P (Icc a b) := (uIcc_of_le hab.le) ▸ hP.continuousOn
  have hq : ContinuousOn q (Icc a b) := (h.continuousOn_test_pairing f).mono
    (fun _ hx => (hpos hx).le)
  obtain ⟨c, he⟩ := eqOn_Icc_const_of_zero_mean hab (fun t => q t - P t) (hq.sub hPc) (by
    intro g hg hs hz
    let k := fun t => ∫ r in a..t, g r
    obtain ⟨hk, hdk, _⟩ := window_primitive hab.le hg hs hz
    have hak : AbsolutelyContinuousOnInterval k a b :=
      (hk.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hdP : (∫ t in a..b, k t * deriv P t) = ∫ t in a..b, k t * F t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hF.ae_hasDerivAt_integral] with t ht htm
      rw [(ht (uIoc_subset_uIcc htm) a (by simp)).deriv]
    have ibp := hak.integral_mul_deriv_eq_deriv_mul hP
    change deriv k = g at hdk
    rw [hdP, hdk, show k b = 0 from hz, show k a = 0 by simp [k]] at ibp
    have weak := h.momentum.tested_zero_mean f ha hab.le g hg hs hz
    change (∫ t in a..b, g t * q t) = -(∫ t in a..b, k t * F t) at weak
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub
      ((hg.continuous.continuousOn.mul hq).intervalIntegrable_of_Icc hab.le)
      ((hg.continuous.continuousOn.mul hPc).intervalIntegrable_of_Icc hab.le)]
    linarith)
  have ea := he (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  have eb := he (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
  change q a - P a = c at ea
  change q b - P b = c at eb
  change q b - q a = P b
  rw [show P a = 0 by simp [P]] at ea
  linarith

end MethbokeAddon.QuasiFeffermanA
