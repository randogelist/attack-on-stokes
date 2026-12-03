import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import QFASafeH1Restart.RelativeTransport

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Set MeasureTheory QFA.Representation
open scoped ContDiff Topology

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
  change f.pairing u t = inner ℝ (u t) (hf.toLp f.value)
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
  have hU : U ⊆ Ioi 0 := by
    intro x hx
    apply hb
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_closedBall b.rIn_lt_rOut.le (Metric.ball_subset_closedBall hx)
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
    have hψR : IntervalIntegrable (fun t => ψ t * R t) volume a b :=
      (hψ.continuous.continuousOn.mul hR).intervalIntegrable_of_Icc hab.le
    have hwR : IntervalIntegrable (fun t => w t * R t) volume a b :=
      (hw.continuous.continuousOn.mul hR).intervalIntegrable_of_Icc hab.le
    have eq' : (∫ t in a..b, ψ t * R t) - d * c = 0 := by
      dsimp [g] at eq
      simp_rw [sub_mul, mul_assoc] at eq
      rwa [intervalIntegral.integral_sub hψR (hwR.const_mul d),
        intervalIntegral.integral_const_mul] at eq
    change (∫ t, ψ t * (R t - c)) = 0
    rw [← win _ (fun t ht => hψs (fun he => ht (by simp [he])))]
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hψR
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
    (fun t ht => show 0 ≤ t from ha.le.trans ht.1)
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
    change (∫ t in a..b, (g * q) t - (g * P) t) = 0
    rw [intervalIntegral.integral_sub
      ((hg.continuous.continuousOn.mul hq).intervalIntegrable_of_Icc hab.le)
      ((hg.continuous.continuousOn.mul hPc).intervalIntegrable_of_Icc hab.le)]
    simp only [Pi.mul_apply]
    linarith)
  have ea := he (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  have eb := he (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
  change q a - P a = c at ea
  change q b - P b = c at eb
  change q b - q a = P b
  rw [show P a = 0 by simp [P]] at ea
  linarith

namespace SpatialMomentumTest

private theorem gradient_continuous (f : SpatialMomentumTest) (j : Fin 3) :
    Continuous (fun x => fderiv ℝ f.value x (coordinateVector j)) :=
  (f.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The spatial test bounds the full convection contraction by kinetic energy.
The constant depends only on the supremum norms of the three test derivatives. -/
theorem exists_convection_bound (f : SpatialMomentumTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Velocity) (t : ℝ), ‖f.convection u t‖ ≤ C * velocityEnergy (u t) := by
  let D := fun (j : Fin 3) (x : Space) => fderiv ℝ f.value x (coordinateVector j)
  have bd (j : Fin 3) : ∃ c : ℝ, ∀ x, ‖D j x‖ ≤ c :=
    (f.compact_support.fderiv_apply ℝ (coordinateVector j)).exists_bound_of_continuous
      (f.gradient_continuous j)
  choose c hc using bd
  refine ⟨∑ j, c j, Finset.sum_nonneg (fun j _ => (norm_nonneg _).trans (hc j 0)), ?_⟩
  intro u t
  have hsq : Integrable (fun x : Space => ‖u t x‖^2) volume :=
    (Lp.memLp (u t)).integrable_norm_pow (p := 2) (by decide)
  have ei : (∫ x : Space, ‖u t x‖^2) = velocityEnergy (u t) := by
    change _ = ‖u t‖^2
    simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) (u t) (u t)).symm
  unfold convection
  rw [← ei, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hsq.const_mul _)
  filter_upwards with x
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  calc
    _ ≤ ‖u t x‖ * (‖u t x‖ * ‖D j x‖) :=
      mul_le_mul (PiLp.norm_apply_le (u t x) j) (norm_inner_le_norm _ _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖u t x‖ * (‖u t x‖ * c j) := by gcongr; exact hc j x
    _ = _ := by ring

/-- The gradient term pairs each weak derivative in spatial L² with a fixed
spatial L² test. This representation is valid at every time. -/
private theorem dissipation_eq_sum (f : SpatialMomentumTest) :
    ∃ d : Fin 3 → SpatialL2, ∀ (G : WeakGradient) (t : ℝ),
      f.dissipation G t = ∑ j : Fin 3, inner ℝ (d j) (G t j) := by
  let D := fun (j : Fin 3) (x : Space) => fderiv ℝ f.value x (coordinateVector j)
  have hd (j : Fin 3) : MemLp (D j) 2 volume :=
    (f.gradient_continuous j).memLp_of_hasCompactSupport
      (f.compact_support.fderiv_apply ℝ (coordinateVector j))
  let d := fun j => (hd j).toLp (D j)
  refine ⟨d, ?_⟩
  intro G t
  have he (j : Fin 3) :
      (fun x : Space => inner ℝ (G t j x) (D j x)) =ᵐ[volume]
        (fun x => inner ℝ (d j x) (G t j x)) := by
    filter_upwards [(hd j).coeFn_toLp] with x hx
    change inner ℝ (G t j x) (D j x) = inner ℝ ((hd j).toLp (D j) x) (G t j x)
    rw [hx, real_inner_comm]
  unfold dissipation
  rw [integral_finsetSum Finset.univ (fun j _ => (integrable_congr (he j)).2
    (L2.integrable_inner (𝕜 := ℝ) (d j) (G t j)))]
  exact Finset.sum_congr rfl fun j _ => (integral_congr_ae (he j)).trans (L2.inner_def _ _).symm

end SpatialMomentumTest

/-- Both tested fluxes are integrable all the way to the initial trace, from
the Leray–Hopf kinetic energy bound and the time L² bound on the gradient. -/
theorem LerayHopf.integrableOn_test_flux {ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (h : LerayHopf ν a u G) (hν : 0 ≤ ν) (f : SpatialMomentumTest) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (f.convection u) (Icc 0 T) volume ∧
      IntegrableOn (f.dissipation G) (Icc 0 T) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo, integrableOn_Icc_iff_integrableOn_Ioo]
  constructor
  · obtain ⟨C, hC, hbound⟩ := f.exists_convection_bound
    have hm := (((h.momentum.locallyIntegrableOn_test_flux f).1).mono_set
      (show Ioo 0 T ⊆ Ioi 0 from fun _ ht => ht.1)).aestronglyMeasurable
    apply Integrable.mono' (g := fun _ => C * velocityEnergy a) (integrable_const _) hm
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact (hbound u t).trans (mul_le_mul_of_nonneg_left (h.velocity_energy_le_initial hν ht.1.le) hC)
  · obtain ⟨d, he⟩ := f.dissipation_eq_sum
    simp_rw [show f.dissipation G = fun t => ∑ j : Fin 3, inner ℝ (d j) (G t j) from funext (he G)]
    apply integrable_finsetSum
    intro j _
    exact (innerSL ℝ (d j)).integrable_comp ((h.gradient_memLp T hT j).integrable (by norm_num))

/-- The finite-window identity reaches time zero with the Leray–Hopf initial
trace and an ordinary integrable flux on the entire closed interval. -/
theorem LerayHopf.test_pairing_from_initial {ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (h : LerayHopf ν a u G) (hν : 0 ≤ ν) (f : SpatialMomentumTest) {T : ℝ} (hT : 0 ≤ T) :
    f.pairing u T - (∫ x : Space, inner ℝ (a x) (f.value x)) =
      ∫ t in (0 : ℝ)..T, f.convection u t - ν * f.dissipation G t := by
  rcases hT.eq_or_lt with rfl | hT
  · simp [SpatialMomentumTest.pairing, h.initial]
  let F := fun t => f.convection u t - ν * f.dissipation G t
  obtain ⟨hc, hd⟩ := h.integrableOn_test_flux hν f hT
  have hi : IntegrableOn F (uIcc 0 T) volume := by
    rw [uIcc_of_le hT.le]
    exact hc.sub (hd.const_mul ν)
  have hright : ContinuousOn (fun s => ∫ t in s..T, F t) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval_left hi
  have hleft : ContinuousOn (fun s => f.pairing u T - f.pairing u s) (Icc 0 T) :=
    continuousOn_const.sub ((h.continuousOn_test_pairing f).mono fun _ hs => hs.1)
  have he : (fun s => f.pairing u T - f.pairing u s) =ᵐ[volume.restrict (Icc 0 T)]
      (fun s => ∫ t in s..T, F t) := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    exact h.test_pairing_increment f hs.1 hs.2.le
  have h0 := Measure.eqOn_Icc_of_ae_eq volume hT.ne he hleft hright
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
  simpa only [SpatialMomentumTest.pairing, h.initial, F] using h0

private theorem LerayHopf.weighted_test_work {ν T : ℝ} {a : SpatialL2}
    {u : Velocity} {G : WeakGradient} (h : LerayHopf ν a u G) (hν : 0 ≤ ν)
    (hT : 0 < T) (f : SpatialMomentumTest) (η : ℝ → ℝ)
    (hη : AbsolutelyContinuousOnInterval η 0 T) :
    let F := fun s => f.convection u s - ν * f.dissipation G s
    let rate := fun s => deriv η s * f.pairing u s + η s * F s
    IntervalIntegrable rate volume 0 T ∧
      (∫ s in (0 : ℝ)..T, rate s) = η T * f.pairing u T - η 0 * f.pairing u 0 := by
  let F := fun s => f.convection u s - ν * f.dissipation G s
  let q := f.pairing u
  let P := fun s => q 0 + ∫ r in (0 : ℝ)..s, F r
  obtain ⟨hc, hd⟩ := h.integrableOn_test_flux hν f hT
  have hi : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 (hc.sub (hd.const_mul ν))
  have hP : AbsolutelyContinuousOnInterval P 0 T :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => q 0) (uIcc 0 T) from contDiffOn_const).absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have matchP (s : ℝ) (hs : s ∈ uIcc 0 T) : P s = q s := by
    rw [uIcc_of_le hT.le] at hs
    have e := h.test_pairing_from_initial hν f hs.1
    have e0 : q 0 = ∫ x : Space, inner ℝ (a x) (f.value x) := by
      simp only [q, SpatialMomentumTest.pairing, h.initial]
    rw [← e0] at e
    change q s - q 0 = ∫ r in (0 : ℝ)..s, F r at e
    dsimp only [P]
    linarith
  have cq : ContinuousOn q (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact (h.continuousOn_test_pairing f).mono fun _ hs => hs.1
  refine ⟨(hη.intervalIntegrable_deriv.mul_continuousOn cq).add (hi.continuousOn_mul hη.continuousOn), ?_⟩
  have e := hη.integral_deriv_mul_eq_sub hP
  rw [matchP T right_mem_uIcc, matchP 0 left_mem_uIcc] at e
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) e
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
  have hm := uIoc_subset_uIcc ht'
  have dp : deriv P t = F t := ((ht hm 0 left_mem_uIcc).const_add (q 0)).deriv
  rw [dp, matchP t hm]

/-- Work identity for a finite sum of solenoidal spatial tests with absolutely
continuous time coefficients. The coefficient derivatives account for the moving
test and both physical fluxes are integrated on the full time interval. -/
theorem LerayHopf.finite_sum_test_work {ν T : ℝ} {a : SpatialL2} {u : Velocity}
    {G : WeakGradient} (h : LerayHopf ν a u G) (hν : 0 ≤ ν) (hT : 0 < T)
    {n : ℕ} (f : Fin n → SpatialMomentumTest) (η : Fin n → ℝ → ℝ)
    (hη : ∀ i, AbsolutelyContinuousOnInterval (η i) 0 T) :
    (∑ i, η i T * (f i).pairing u T) - (∑ i, η i 0 * (f i).pairing u 0) =
      ∫ s in (0 : ℝ)..T, ∑ i, (deriv (η i) s * (f i).pairing u s +
        η i s * ((f i).convection u s - ν * (f i).dissipation G s)) := by
  have hw (i : Fin n) := h.weighted_test_work hν hT (f i) (η i) (hη i)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hw i).1), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (hw i).2.symm

end MethbokeAddon.QuasiFeffermanA
