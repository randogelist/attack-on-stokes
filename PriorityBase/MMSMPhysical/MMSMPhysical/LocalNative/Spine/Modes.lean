import MMSMPhysical.CXCore.main
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

set_option autoImplicit false

/-!
Scalar statements G01 through G05 extracted from
PriorityBase/CanonicalIdentities/Native/QFASafeH1Restart/HeatModeEnergy.lean
at 37fdf3fe60a8f55f75f226c61307581a4bdb5058. The only omitted theorem
uses the original three-dimensional whole-space model. The two shift
lemmas below are new. No dependency on that package is required.
-/
namespace MMSMPhysical.LocalNative.ScalarMode

open Set MeasureTheory
open scoped ContDiff Topology

/-- One real component of a forced Fourier heat mode with damping rate k. -/
noncomputable def forcedHeatMode (k a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-k*t) * a + ∫ s in (0 : ℝ)..t, Real.exp (-k*(t-s)) * f s

private theorem forcedHeatMode_factor (k a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    forcedHeatMode k a f t =
      Real.exp (-k*t) * (a + ∫ s in (0 : ℝ)..t, Real.exp (k*s) * f s) := by
  rw [forcedHeatMode, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have he : Real.exp (-k*(t-s)) = Real.exp (-k*t) * Real.exp (k*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [he, mul_assoc]

/-- An integrable forcing gives an absolutely continuous mode satisfying the
forced heat equation almost everywhere on the whole closed window. -/
theorem forcedHeatMode_evolution {T : ℝ} (k a : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 T) :
    let v := forcedHeatMode k a f
    AbsolutelyContinuousOnInterval v 0 T ∧
      ∀ᵐ t : ℝ, t ∈ uIcc 0 T → HasDerivAt v (f t - k*v t) t := by
  let m := fun t : ℝ => Real.exp (-k*t)
  let F := fun t : ℝ => Real.exp (k*t) * f t
  let P := fun t => a + ∫ s in (0 : ℝ)..t, F s
  have hi : IntervalIntegrable F volume 0 T := hf.continuousOn_mul (by fun_prop)
  have he : forcedHeatMode k a f = m * P := funext (forcedHeatMode_factor k a f)
  have hm : ContDiff ℝ 1 m := by dsimp [m]; fun_prop
  have hp : AbsolutelyContinuousOnInterval P 0 T :=
    (show ContDiffOn ℝ 1 (fun _ : ℝ => a) (uIcc 0 T) from contDiffOn_const).absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  dsimp only
  rw [he]
  refine ⟨hm.contDiffOn.absolutelyContinuousOnInterval.mul hp, ?_⟩
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht htI
  have dP : HasDerivAt P (F t) t := (ht htI 0 left_mem_uIcc).const_add a
  have dm : HasDerivAt m (m t * (-k)) t := by
    simpa [m] using ((hasDerivAt_id t).const_mul (-k)).exp
  have h1 : m t * Real.exp (k*t) = 1 := by
    rw [show m t = Real.exp (-k*t) from rfl, ← Real.exp_add]
    simp
  apply (dm.mul dP).congr_deriv
  change (m t * (-k)) * P t + m t * (Real.exp (k*t) * f t) = f t - k * (m t * P t)
  rw [← mul_assoc (m t) (Real.exp (k*t)), h1, one_mul]
  ring

/-- Exact energy and dissipated energy from the literal Duhamel formula,
including the undamped zero-frequency mode. -/
theorem forcedHeatMode_energy {T : ℝ} (k a : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 T) :
    let v := forcedHeatMode k a f
    v T ^ 2 + (2*k) * (∫ t in (0 : ℝ)..T, v t ^ 2) =
      a ^ 2 + 2 * ∫ t in (0 : ℝ)..T, f t * v t := by
  let v := forcedHeatMode k a f
  obtain ⟨hv, hD⟩ := forcedHeatMode_evolution k a f hf
  have hwork : IntervalIntegrable (fun t => f t * v t) volume 0 T :=
    hf.mul_continuousOn hv.continuousOn
  have hsquare : IntervalIntegrable (fun t => v t^2) volume 0 T :=
    (hv.continuousOn.pow 2).intervalIntegrable
  have hE := hv.integral_deriv_mul_eq_sub hv
  change (∫ t in (0 : ℝ)..T, deriv v t * v t + v t * deriv v t) = v T * v T - v 0 * v 0 at hE
  have hterms : (∫ t in (0 : ℝ)..T, deriv v t * v t + v t * deriv v t) =
      ∫ t in (0 : ℝ)..T, 2 * (f t * v t) - (2*k) * v t^2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hD] with t ht htm
    have dh : deriv v t = f t - k*v t := (ht (uIoc_subset_uIcc htm)).deriv
    rw [dh]
    ring
  rw [hterms, intervalIntegral.integral_sub (hwork.const_mul 2) (hsquare.const_mul (2*k)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show v 0 = a by simp [v, forcedHeatMode]] at hE
  change v T ^ 2 + _ = _
  linarith only [hE, show v T * v T = v T^2 by ring, show a*a = a^2 by ring]

/-- The squared damping multiplier is controlled by one derivative of the
initial energy and the L² forcing, with constant one at every frequency. -/
theorem forcedHeatMode_dissipation {T : ℝ} (hT : 0 ≤ T) (k a : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 T) (hf₂ : IntervalIntegrable (fun t => f t^2) volume 0 T) :
    let v := forcedHeatMode k a f
    k * v T^2 + k^2 * (∫ t in (0 : ℝ)..T, v t^2) ≤ k * a^2 + ∫ t in (0 : ℝ)..T, f t^2 := by
  let v := forcedHeatMode k a f
  have hv := (forcedHeatMode_evolution k a f hf).1.continuousOn
  have hwork : IntervalIntegrable (fun t => f t*v t) volume 0 T := hf.mul_continuousOn hv
  have hv₂ : IntervalIntegrable (fun t => v t^2) volume 0 T := (hv.pow 2).intervalIntegrable
  have hy := intervalIntegral.integral_mono_on hT (hwork.const_mul (2*k)) (hf₂.add (hv₂.const_mul (k^2)))
    (fun t _ => show 2*k*(f t*v t) ≤ f t^2 + k^2*v t^2 by nlinarith only [sq_nonneg (f t - k*v t)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf₂ (hv₂.const_mul (k^2)),
    intervalIntegral.integral_const_mul] at hy
  have he := forcedHeatMode_energy k a f hf
  change v T ^ 2 + (2*k) * (∫ t in (0 : ℝ)..T, v t ^ 2) = a^2 + 2 * ∫ t in (0 : ℝ)..T, f t * v t at he
  change k * v T^2 + _ ≤ _
  nlinarith only [hy, congrArg (fun x : ℝ => k*x) he]

/-- A measurable choice of forcing gives a jointly measurable Duhamel solution
in the spectral parameter and time, including on windows with reversed endpoints. -/
theorem measurable_forcedHeatMode {X : Type*} [MeasurableSpace X] {k a : X → ℝ}
    {f : X × ℝ → ℝ} (hk : Measurable k) (ha : Measurable a) (hf : Measurable f) :
    Measurable (fun z : X × ℝ => forcedHeatMode (k z.1) (a z.1) (fun s => f (z.1,s)) z.2) := by
  let K := fun z : (X × ℝ) × ℝ => Real.exp (-k z.1.1*(z.1.2-z.2)) * f (z.1.1,z.2)
  have hK : Measurable K := by dsimp [K]; fun_prop
  let A := {z : (X × ℝ) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.2}
  let B := {z : (X × ℝ) × ℝ | z.1.2 < z.2 ∧ z.2 ≤ 0}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hB : MeasurableSet B := (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have hiA := (hK.indicator hA).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have hiB := (hK.indicator hB).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have hinit : Measurable (fun z : X × ℝ => Real.exp (-k z.1*z.2) * a z.1) := by fun_prop
  have hform (z : X × ℝ) : forcedHeatMode (k z.1) (a z.1) (fun s => f (z.1,s)) z.2 =
      Real.exp (-k z.1*z.2) * a z.1 + ((∫ s, A.indicator K (z,s)) - ∫ s, B.indicator K (z,s)) := by
    unfold forcedHeatMode intervalIntegral
    have h₁ : (fun s => A.indicator K (z,s)) = (Ioc 0 z.2).indicator (fun s => K (z,s)) := rfl
    have h₂ : (fun s => B.indicator K (z,s)) = (Ioc z.2 0).indicator (fun s => K (z,s)) := rfl
    rw [h₁, h₂, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  simp only [hform]
  exact hinit.add (hiA.measurable.sub hiB.measurable)

/-- The weighted terminal energy and integrated squared damping of a measurable
family of forced modes are both finite. The estimate uses only initial weighted
energy and square-integrable forcing on the frequency-time product. -/
theorem forcedHeatMode_spectral_budget {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {T : ℝ} (hT : 0 ≤ T) (k a : X → ℝ) (f : X × ℝ → ℝ)
    (hk : Measurable k) (hk₀ : ∀ x, 0 ≤ k x) (ha : Measurable a) (hf : Measurable f)
    (hi : Integrable (fun x => k x * a x^2) μ)
    (hf₂ : MemLp f 2 (μ.prod (volume.restrict (Ioc 0 T)))) :
    let τ := (volume : Measure ℝ).restrict (Ioc 0 T)
    let v := fun z : X × ℝ => forcedHeatMode (k z.1) (a z.1) (fun s => f (z.1,s)) z.2
    let E := fun x => k x * v (x,T)^2
    let D := fun z : X × ℝ => (k z.1)^2 * v z^2
    Integrable E μ ∧ Integrable D (μ.prod τ) ∧
      (∫ x, E x ∂μ) + ∫ z, D z ∂μ.prod τ ≤
        (∫ x, k x * a x^2 ∂μ) + ∫ z, (f z)^2 ∂μ.prod τ := by
  let τ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let v := fun z : X × ℝ => forcedHeatMode (k z.1) (a z.1) (fun s => f (z.1,s)) z.2
  let E := fun x => k x * v (x,T)^2
  let D := fun z : X × ℝ => (k z.1)^2 * v z^2
  let R := fun x => k x * a x^2 + ∫ s, f (x,s)^2 ∂τ
  have hv : Measurable v := measurable_forcedHeatMode hk ha hf
  have hE : Measurable E := hk.mul ((hv.comp (measurable_id.prodMk measurable_const)).pow_const 2)
  have hD : Measurable D := ((hk.comp measurable_fst).pow_const 2).mul (hv.pow_const 2)
  have hEn (x) : 0 ≤ E x := mul_nonneg (hk₀ x) (sq_nonneg _)
  have hDn (z) : 0 ≤ D z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsquare : Integrable (fun z => f z^2) (μ.prod τ) :=
    (memLp_two_iff_integrable_sq hf₂.aestronglyMeasurable).1 hf₂
  have hR : Integrable R μ := hi.add hsquare.integral_prod_left
  have hsec : ∀ᵐ x ∂μ, Integrable (fun s => D (x,s)) τ ∧
      E x + ∫ s, D (x,s) ∂τ ≤ R x := by
    filter_upwards [hsquare.prod_right_ae] with x hx
    have hm : AEStronglyMeasurable (fun s => f (x,s)) τ :=
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have h₂ : MemLp (fun s => f (x,s)) 2 τ := (memLp_two_iff_integrable_sq hm).2 hx
    have hfi : IntervalIntegrable (fun s => f (x,s)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (h₂.integrable (by norm_num))
    have hfi₂ : IntervalIntegrable (fun s => f (x,s)^2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hx
    have hc := (forcedHeatMode_evolution (k x) (a x) _ hfi).1.continuousOn
    have hd := (hc.pow 2).intervalIntegrable (μ := volume)
    have h := forcedHeatMode_dissipation hT (k x) (a x) _ hfi hfi₂
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (hd.const_mul ((k x)^2)), ?_⟩
    change E x + (∫ s, (k x)^2 * v (x,s)^2 ∂τ) ≤ R x
    rw [integral_const_mul]
    simpa only [intervalIntegral.integral_of_le hT] using h
  have hDE (x) : 0 ≤ ∫ s, D (x,s) ∂τ := integral_nonneg (fun _ => hDn _)
  have hEi : Integrable E μ := hR.mono' hE.aestronglyMeasurable (hsec.mono fun x hx => by
    rw [Real.norm_of_nonneg (hEn x)]
    exact (le_add_of_nonneg_right (hDE x)).trans hx.2)
  have hDi : Integrable D (μ.prod τ) := (integrable_prod_iff hD.aestronglyMeasurable).2
    ⟨hsec.mono fun x hx => hx.1, by
      simp only [Real.norm_of_nonneg (hDn _)]
      refine hR.mono' hD.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hsec] with x hx
      rw [Real.norm_of_nonneg (hDE x)]
      exact (le_add_of_nonneg_left (hEn x)).trans hx.2⟩
  refine ⟨hEi, hDi, ?_⟩
  have hb := integral_mono_ae (hEi.add hDi.integral_prod_left) hR (hsec.mono fun x hx => hx.2)
  change (∫ x, E x + ∫ s, D (x,s) ∂τ ∂μ) ≤ ∫ x, k x * a x^2 + ∫ s, f (x,s)^2 ∂τ ∂μ at hb
  rw [integral_add hEi hDi.integral_prod_left, integral_add hi hsquare.integral_prod_left] at hb
  change (∫ x, E x ∂μ) + (∫ z, D z ∂μ.prod τ) ≤
    (∫ x, k x * a x^2 ∂μ) + ∫ z, f z^2 ∂μ.prod τ
  rw [integral_prod D hDi, integral_prod (fun z => f z^2) hsquare]
  exact hb


/-- Damping the trajectory by exp (−νt) converts the homogeneous
heat rate into the rate ν(1+ρ²) used by the inhomogeneous graph. -/
theorem shifted (k ν a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    forcedHeatMode (k+ν) a (fun s => Real.exp (-ν*s) * f s) t =
      Real.exp (-ν*t) * forcedHeatMode k a f t := by
  rw [forcedHeatMode_factor, forcedHeatMode_factor, ← mul_assoc, ← Real.exp_add,
    show -(k+ν)*t = -ν*t + -k*t by ring]
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  change Real.exp ((k + ν) * s) * (Real.exp (-ν * s) * f s) = Real.exp (k * s) * f s
  rw [← mul_assoc, ← Real.exp_add, show (k+ν)*s + -ν*s = k*s by ring]

/-- G05 on an arbitrary frequency measure with the inhomogeneous
damping. No nonzero lower bound on ρ is used. -/
theorem shifted_budget {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {T : ℝ} (hT : 0 ≤ T) (ν : ℝ) (hν : 0 ≤ ν)
    (ρ a : X → ℝ) (f : X × ℝ → ℝ)
    (hr : Measurable ρ) (ha : Measurable a) (hf : Measurable f)
    (hi : Integrable (fun x => (ν * ρ x ^ 2 + ν) * a x^2) μ)
    (hf₂ : MemLp f 2 (μ.prod (volume.restrict (Ioc 0 T)))) :
    let τ := (volume : Measure ℝ).restrict (Ioc 0 T)
    let k := fun x => ν * ρ x ^ 2 + ν
    let v := fun z : X × ℝ => Real.exp (-ν*z.2) *
      forcedHeatMode (ν * ρ z.1 ^ 2) (a z.1) (fun s => f (z.1,s)) z.2
    let E := fun x => k x * v (x,T)^2
    let D := fun z : X × ℝ => (k z.1)^2 * v z^2
    Integrable E μ ∧ Integrable D (μ.prod τ) ∧
      (∫ x, E x ∂μ) + ∫ z, D z ∂μ.prod τ ≤
        (∫ x, k x * a x^2 ∂μ) + ∫ z, (Real.exp (-ν*z.2) * f z)^2 ∂μ.prod τ := by
  have hw : MemLp (fun z : X × ℝ => Real.exp (-ν*z.2) * f z) 2
      (μ.prod (volume.restrict (Ioc 0 T))) := by
    refine hf₂.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    have ht := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T)))
    filter_upwards [ht] with z hz
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hν) hz.1.le)
  have hb := forcedHeatMode_spectral_budget μ hT (fun x => ν * ρ x ^ 2 + ν)
    a (fun z : X × ℝ => Real.exp (-ν*z.2) * f z)
    (by fun_prop) (fun _ => by positivity) ha (by fun_prop) hi hw
  dsimp only at hb ⊢
  simp only [shifted] at hb
  exact hb

end MMSMPhysical.LocalNative.ScalarMode
