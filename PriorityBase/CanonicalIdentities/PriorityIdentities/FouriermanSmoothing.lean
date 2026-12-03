import PriorityIdentities.FouriermanUniformTrace
import Mathlib.MeasureTheory.Function.Holder

namespace Mejor.Fourierman
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
variable {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)

section Multiplier
variable {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G)

private def multiplier (a : G → ℝ) (ha : MemLp a ∞ μ) : Lp E 1 μ →L[ℝ] Lp E 1 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).holderL μ ∞ 1 1 (ha.toLp a)

private theorem multiplier_ae (a : G → ℝ) (ha : MemLp a ∞ μ) (F : Lp E 1 μ) :
    multiplier μ a ha F =ᵐ[μ] fun ξ => a ξ • F ξ := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  filter_upwards [L.coeFn_holder (r := 1) (ha.toLp a) F,ha.coeFn_toLp] with ξ he hv
  change L.holder 1 (ha.toLp a) F ξ = _
  rw [he,hv]
  rfl
end Multiplier

section Heat
variable {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)

include hw in
private theorem heat_bounded (b : ℝ) (hb : 0 ≤ b) : MemLp (fun ξ => Real.exp (-b*‖wave ξ‖^2)) ∞ μ := by
  apply memLp_top_of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1
  apply Eventually.of_forall
  intro ξ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _))

/-- The linear heat semigroup on the Fourier Wiener space. -/
def fouriermanHeatPropagator (b : ℝ) (hb : 0 ≤ b) : Lp V 1 μ →L[ℝ] Lp V 1 μ :=
  multiplier μ _ (heat_bounded μ wave hw b hb)

theorem fourierman_propagator_ae (b : ℝ) (hb : 0 ≤ b) (F : Lp V 1 μ) :
    fouriermanHeatPropagator μ wave hw b hb F =ᵐ[μ] fun ξ => Real.exp (-b*‖wave ξ‖^2) • F ξ :=
  multiplier_ae μ _ _ F

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddRightInvariant]

private theorem propagate_convection {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (F H : Lp V 1 μ) :
    fouriermanHeatPropagator μ wave hw b hb (fouriermanHeatL1Bilinear μ wave hw a ha F H) =
      fouriermanHeatL1Bilinear μ wave hw (a+b) (add_pos_of_pos_of_nonneg ha hb) F H := by
  apply Lp.ext
  filter_upwards [fourierman_propagator_ae μ wave hw b hb (fouriermanHeatL1Bilinear μ wave hw a ha F H),
    fourierman_heat_flux_rows μ wave hw F H ha,fourierman_heat_flux_rows μ wave hw F H (add_pos_of_pos_of_nonneg ha hb)]
    with ξ hp hl hr
  rw [hp,hl,hr,smul_smul,← Real.exp_add]
  congr 3
  ring

/-- After any positive elapsed time the very same mild path solves the
ordinary, unweighted Duhamel equation from its finite Wiener velocity at
that time. Only the convection on the new time interval appears. -/
theorem fourierman_mild_time_shift {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V)
    (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U)
    (s t : Ioc (0:ℝ) h) (hst : s.val ≤ t.val) :
    fouriermanUnweight U t.val =
      fouriermanHeatPropagator μ wave hw (ν*(t.val-s.val)) (mul_nonneg hν.le (sub_nonneg.mpr hst)) (fouriermanUnweight U s.val) -
      ∫ r in s.val..t.val, fouriermanLaggedConvection μ wave hw hν t.val (fouriermanUnweight U) (fouriermanUnweight U) r := by
  let S := fouriermanHeatPropagator μ wave hw (ν*(t.val-s.val)) (mul_nonneg hν.le (sub_nonneg.mpr hst))
  let J := fun q => fouriermanLaggedConvection μ wave hw hν q (fouriermanUnweight U) (fouriermanUnweight U)
  have free (q : Ioc (0:ℝ) h) :
      ⇑(fouriermanUnweight A q.val) =ᵐ[μ] fun ξ => Real.exp (-(ν*q*‖wave ξ‖^2)) • f ξ := by
    simp only [fouriermanUnweight,dif_pos q.property]
    filter_upwards [Lp.coeFn_smul (q.val^(-(1/4:ℝ))) (A q),hfree q] with ξ he hf
    rw [he,Pi.smul_apply,hf,smul_smul,← Real.rpow_add q.property.1,neg_add_cancel,Real.rpow_zero,one_smul]
  have freeT : S (fouriermanUnweight A s.val) = fouriermanUnweight A t.val := by
    apply Lp.ext
    filter_upwards [fourierman_propagator_ae μ wave hw (ν*(t.val-s.val)) (mul_nonneg hν.le (sub_nonneg.mpr hst)) (fouriermanUnweight A s.val),
      free s,free t] with ξ hp hs ht
    rw [hp,hs,ht,smul_smul,← Real.exp_add]
    congr 2
    ring
  have intS := (fourierman_elapsed_duhamel μ wave hw hν hh U U s).1
  have intT := (fourierman_elapsed_duhamel μ wave hw hν hh U U t).1
  have old : S (∫ r in (0:ℝ)..s.val, J s.val r) = ∫ r in (0:ℝ)..s.val, J t.val r := by
    refine (S.intervalIntegral_comp_comm (f := J s.val) intS).symm.trans ?_
    apply intervalIntegral.integral_congr_Ioo_of_le s.property.1.le
    intro r hr
    have hrs := hr.2
    have hrt := hrs.trans_le hst
    simp only [J,fouriermanLaggedConvection,dif_pos hrs,dif_pos hrt]
    have eqL := propagate_convection μ wave hw (mul_pos hν (sub_pos.mpr hrs)) (mul_nonneg hν.le (sub_nonneg.mpr hst))
      (fouriermanUnweight U r) (fouriermanUnweight U r)
    convert eqL using 2 <;> first | rfl | ring
  have split := intervalIntegral.integral_add_adjacent_intervals
    (intT.mono_set' (c := 0) (d := s.val) (by rw [uIoc_of_le s.property.1.le,uIoc_of_le t.property.1.le]; exact Ioc_subset_Ioc_right hst))
    (intT.mono_set' (c := s.val) (d := t.val) (by rw [uIoc_of_le hst,uIoc_of_le t.property.1.le]; exact Ioc_subset_Ioc_left s.property.1.le))
  have hs := (fourierman_mild_iff_elapsed μ wave hw hν hh A U).mp hfix s
  have ht := (fourierman_mild_iff_elapsed μ wave hw hν hh A U).mp hfix t
  change fouriermanUnweight U t.val = S (fouriermanUnweight U s.val) - ∫ r in s.val..t.val, J t.val r
  change fouriermanUnweight U s.val = fouriermanUnweight A s.val - ∫ r in (0:ℝ)..s.val, J s.val r at hs
  rw [hs,map_sub,freeT,old,sub_sub,split]
  exact ht

/-- Each increment of the weight count is half a spatial derivative. -/
def fouriermanWienerWeight (wave : G → V) (n : ℕ) (ξ : G) : ℝ := (1+Real.sqrt ‖wave ξ‖)^n

private theorem w_nonneg (n : ℕ) (ξ : G) : 0 ≤ fouriermanWienerWeight wave n ξ := by
  unfold fouriermanWienerWeight
  positivity

private theorem w_submul (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖) (n : ℕ) (x y : G) :
    fouriermanWienerWeight wave n x ≤ fouriermanWienerWeight wave n y * fouriermanWienerWeight wave n (x-y) := by
  unfold fouriermanWienerWeight
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h := Real.sqrt_le_sqrt (hsub x y)
  have hs : Real.sqrt (‖wave y‖ + ‖wave (x-y)‖) ≤ Real.sqrt ‖wave y‖ + Real.sqrt ‖wave (x-y)‖ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (norm_nonneg (wave y)),Real.sq_sqrt (norm_nonneg (wave (x-y))),
      mul_nonneg (Real.sqrt_nonneg ‖wave y‖) (Real.sqrt_nonneg ‖wave (x-y)‖)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg ‖wave y‖) (Real.sqrt_nonneg ‖wave (x-y)‖)]

private theorem heat_half {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Real.exp (-b*x^2) * Real.sqrt x ≤ b^(-(1/4:ℝ)) := by
  let e := Real.exp (-b*x^2)
  have he : 0 < e := Real.exp_pos _
  have he' : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))
  have hes : e ≤ Real.sqrt e := by
    have := Real.sq_sqrt he.le
    nlinarith [mul_le_mul_of_nonneg_left he' he.le, Real.sqrt_nonneg e]
  calc
    _ ≤ Real.sqrt e * Real.sqrt x := mul_le_mul_of_nonneg_right hes (Real.sqrt_nonneg _)
    _ = Real.sqrt (e*x) := (Real.sqrt_mul he.le x).symm
    _ ≤ Real.sqrt (Real.sqrt b)⁻¹ := Real.sqrt_le_sqrt (fourierman_heat_derivative_bound hb x)
    _ = _ := by
      rw [Real.sqrt_inv,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hb.le,Real.rpow_neg hb.le]
      norm_num

private def gain (b : ℝ) := b^(-(1/2:ℝ)) + (b/2)^(-(3/4:ℝ))
private theorem heat_gain {b : ℝ} (hb : 0 < b) (x : ℝ) (hx : 0 ≤ x) :
    (1+Real.sqrt x) * (Real.exp (-b*x^2) * x) ≤ gain b := by
  have hh : 0 < b/2 := by positivity
  have h₁ := fourierman_heat_derivative_bound hb x
  have h₂ := fourierman_heat_derivative_bound hh x
  have h₃ := heat_half hh x
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hb.le] at h₁
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hh.le] at h₂
  have h₄ := mul_le_mul h₂ h₃ (by positivity) (Real.rpow_nonneg hh.le _)
  rw [← Real.rpow_add hh] at h₄
  have he : Real.exp (-b*x^2) = Real.exp (-(b/2)*x^2) * Real.exp (-(b/2)*x^2) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold gain
  rw [show -(1/2:ℝ) + -(1/4:ℝ) = -(3/4:ℝ) by norm_num] at h₄
  rw [he] at h₁ ⊢
  nlinarith only [h₁,h₄]

private def truncWeight (wave : G → V) (n N : ℕ) (ξ : G) := min (fouriermanWienerWeight wave n ξ) (N:ℝ)
include hw in
private theorem trunc_bounded (n N : ℕ) : MemLp (truncWeight wave n N) ∞ μ := by
  apply memLp_top_of_bound (by apply Measurable.aestronglyMeasurable; unfold truncWeight fouriermanWienerWeight; fun_prop) (N:ℝ)
  exact Eventually.of_forall fun ξ => by
    rw [truncWeight,Real.norm_of_nonneg (le_min (w_nonneg wave n ξ) (Nat.cast_nonneg _))]
    exact min_le_right _ _

private def trunc (n N : ℕ) : Lp V 1 μ →L[ℝ] Lp V 1 μ := multiplier μ _ (trunc_bounded μ wave hw n N)

private theorem trunc_norm (n N : ℕ) (F : Lp V 1 μ) :
    ‖trunc μ wave hw n N F‖ = ∫ ξ, truncWeight wave n N ξ * ‖F ξ‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [multiplier_ae μ _ (trunc_bounded μ wave hw n N) F] with ξ he
  rw [show trunc μ wave hw n N F ξ = _ from he,norm_smul,truncWeight,Real.norm_of_nonneg (le_min (w_nonneg wave n ξ) (Nat.cast_nonneg _))]


private theorem gain_nn {b : ℝ} (hb : 0 < b) : 0 ≤ gain b := by unfold gain; positivity

/-- A positive heat lag gains a half derivative from any finite input
moment, uniformly in the cutoff used to measure the new moment. -/
private theorem trunc_free (n N : ℕ) {b : ℝ} (hb : 0 < b) (F : Lp V 1 μ)
    (hi : Integrable (fun ξ => fouriermanWienerWeight wave n ξ * ‖F ξ‖) μ) :
    ‖trunc μ wave hw (n+1) N (fouriermanHeatPropagator μ wave hw b hb.le F)‖ ≤
      (1+b^(-(1/4:ℝ))) * ∫ ξ, fouriermanWienerWeight wave n ξ * ‖F ξ‖ ∂μ := by
  rw [trunc_norm,← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall (fun ξ => mul_nonneg (le_min (w_nonneg wave _ _) (Nat.cast_nonneg N)) (norm_nonneg _))
  · exact hi.const_mul _
  filter_upwards [fourierman_propagator_ae μ wave hw b hb.le F] with ξ h
  rw [h,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  let x := ‖wave ξ‖
  let k := fouriermanWienerWeight wave n ξ
  have he : Real.exp (-b*x^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))
  have hs : (1+Real.sqrt x) * Real.exp (-b*x^2) ≤ 1+b^(-(1/4:ℝ)) := by
    nlinarith only [he,heat_half hb x]
  have hwgt : truncWeight wave (n+1) N ξ ≤ k * (1+Real.sqrt x) := by
    simpa only [truncWeight,k,x,fouriermanWienerWeight,pow_succ] using min_le_left (fouriermanWienerWeight wave (n+1) ξ) (N:ℝ)
  calc
    _ ≤ (k*(1+Real.sqrt x)) * (Real.exp (-b*x^2)*‖F ξ‖) := mul_le_mul_of_nonneg_right hwgt (by positivity)
    _ = ((1+Real.sqrt x)*Real.exp (-b*x^2))*(k*‖F ξ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (mul_nonneg (w_nonneg wave _ _) (norm_nonneg _))

/-- The measured convection gains the same half derivative with a time
singularity of order three quarters, which is locally integrable. -/
private theorem trunc_nonlinear (n N : ℕ) (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    {b : ℝ} (hb : 0 < b) (F H : Lp V 1 μ)
    (hF : Integrable (fun ξ => fouriermanWienerWeight wave n ξ * ‖F ξ‖) μ)
    (hH : Integrable (fun ξ => fouriermanWienerWeight wave n ξ * ‖H ξ‖) μ) :
    ‖trunc μ wave hw (n+1) N (fouriermanHeatL1Bilinear μ wave hw b hb F H)‖ ≤ gain b *
      ((∫ ξ, fouriermanWienerWeight wave n ξ * ‖F ξ‖ ∂μ) * ∫ ξ, fouriermanWienerWeight wave n ξ * ‖H ξ‖ ∂μ) := by
  let w := fouriermanWienerWeight wave n
  let f := fun y => w y * ‖F y‖
  let g := fun y => w y * ‖H y‖
  let L := ContinuousLinearMap.mul ℝ ℝ
  let B := convolution f g L μ
  have hi : Integrable B μ := hF.integrable_convolution L hH
  let A (x y : G) := Real.exp (-b*‖wave x‖^2) •
    ((Complex.I * inner ℂ (wave x) (F y)) • (ℂ ∙ wave x)ᗮ.starProjection (H (x-y)))
  have hp (x y : G) : ‖truncWeight wave (n+1) N x • A x y‖ ≤ gain b * (f y * g (x-y)) := by
    let r := ‖wave x‖
    let p := (ℂ ∙ wave x)ᗮ
    have hproj : ‖p.starProjection (H (x-y))‖ ≤ ‖H (x-y)‖ :=
      (p.starProjection.le_opNorm _).trans ((mul_le_mul_of_nonneg_right p.starProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))
    have kernel : ‖A x y‖ ≤ (Real.exp (-b*r^2)*r) * (‖F y‖*‖H (x-y)‖) := by
      dsimp only [A]
      rw [norm_smul,norm_smul,norm_mul,Complex.norm_I,one_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ Real.exp (-b*r^2) * ((r*‖F y‖)*‖H (x-y)‖) := by
          gcongr
          exact norm_inner_le_norm _ _
        _ = _ := by ring
    have ww := w_submul wave hsub n x y
    have hwgt : truncWeight wave (n+1) N x ≤ (w y*w (x-y))*(1+Real.sqrt r) := by
      refine (min_le_left _ _).trans ?_
      change _ ^ (n+1) ≤ _
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ww (by positivity)
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ truncWeight wave (n+1) N x from le_min (w_nonneg wave _ _) (Nat.cast_nonneg _))]
    calc
      _ ≤ ((w y*w (x-y))*(1+Real.sqrt r))*((Real.exp (-b*r^2)*r)*(‖F y‖*‖H (x-y)‖)) :=
        mul_le_mul hwgt kernel (norm_nonneg _) (mul_nonneg (mul_nonneg (w_nonneg wave _ _) (w_nonneg wave _ _)) (by positivity))
      _ = ((1+Real.sqrt r)*(Real.exp (-b*r^2)*r))*(f y*g (x-y)) := by dsimp [f,g]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (heat_gain hb r (norm_nonneg _))
        (mul_nonneg (mul_nonneg (w_nonneg wave _ _) (norm_nonneg _)) (mul_nonneg (w_nonneg wave _ _) (norm_nonneg _)))
  let Z := fouriermanHeatL1Bilinear μ wave hw b hb F H
  have he : ∀ᵐ x ∂μ, ‖trunc μ wave hw (n+1) N Z x‖ ≤ gain b * B x := by
    filter_upwards [multiplier_ae μ _ (trunc_bounded μ wave hw (n+1) N) Z,
      fourierman_heatL1Bilinear_ae μ wave hw b hb F H,hF.ae_convolution_exists L hH] with x hm hz hx
    change multiplier μ _ (trunc_bounded μ wave hw (n+1) N) Z x = _ at hm
    change Z x = ∫ y, A x y ∂μ at hz
    change Integrable (fun y => f y * g (x-y)) μ at hx
    change ‖multiplier μ _ (trunc_bounded μ wave hw (n+1) N) Z x‖ ≤ gain b * ∫ y, f y * g (x-y) ∂μ
    rw [hm,hz,← integral_smul,← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (hx.const_mul _) (Eventually.of_forall (hp x)))
  rw [L1.norm_eq_integral_norm]
  refine (integral_mono_ae (L1.integrable_coeFn _).norm (hi.const_mul _) he).trans_eq ?_
  rw [integral_const_mul]
  exact congrArg (gain b * ·) (integral_convolution L hF hH)

private theorem untruncate (n : ℕ) (F : Lp V 1 μ) {B : ℝ} (hb : ∀ N, ‖trunc μ wave hw n N F‖ ≤ B) :
    Integrable (fun ξ => fouriermanWienerWeight wave n ξ * ‖F ξ‖) μ ∧
      (∫ ξ, fouriermanWienerWeight wave n ξ * ‖F ξ‖ ∂μ) ≤ B := by
  let Z := fun N => trunc μ wave hw n N F
  let v := fun ξ => fouriermanWienerWeight wave n ξ • F ξ
  have hm : AEStronglyMeasurable v μ := by
    dsimp only [v,fouriermanWienerWeight]
    apply Measurable.aestronglyMeasurable
    fun_prop (disch := exact (Lp.stronglyMeasurable _).measurable)
  have hc : ∀ᵐ ξ ∂μ, Tendsto (fun N => Z N ξ) atTop (𝓝 (v ξ)) := by
    filter_upwards [ae_all_iff.mpr (fun N => multiplier_ae μ _ (trunc_bounded μ wave hw n N) F)] with ξ he
    obtain ⟨m,hm⟩ := exists_nat_ge (fouriermanWienerWeight wave n ξ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with N hN
    change v ξ = Z N ξ
    rw [show Z N ξ = _ from he N]
    exact congrArg (· • F ξ) (min_eq_left (hm.trans (Nat.cast_le.mpr hN))).symm
  have hnorm : ∀ N, eLpNorm (Z N) 1 μ ≤ ENNReal.ofReal B := by
    intro N
    rw [← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb N)
  have he := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hnorm) (fun N => Lp.aestronglyMeasurable (Z N)) hc
  have hi := memLp_one_iff_integrable.mp (show MemLp v 1 μ from ⟨hm,he.trans_lt ENNReal.ofReal_lt_top⟩)
  have hv : (fun ξ => ‖v ξ‖) = fun ξ => fouriermanWienerWeight wave n ξ * ‖F ξ‖ :=
    funext fun ξ => by simp only [v,norm_smul,Real.norm_of_nonneg (w_nonneg wave n ξ)]
  rw [← hv]
  refine ⟨hi.norm,?_⟩
  rw [integral_norm_eq_lintegral_enorm hm]
  rw [eLpNorm_one_eq_lintegral_enorm] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal ((norm_nonneg _).trans (hb 0))).le

private theorem gain_integrable {ν l : ℝ} (hν : 0 < ν) (hl : 0 ≤ l) :
    IntervalIntegrable (fun q => gain (ν*q)) volume 0 l := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
  have ha := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := l) (by norm_num : (-1:ℝ) < -(1/2:ℝ))).1
  have hb := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := l) (by norm_num : (-1:ℝ) < -(3/4:ℝ))).1
  apply ((ha.const_mul (ν^(-(1/2:ℝ)))).add (hb.const_mul ((ν/2)^(-(3/4:ℝ))))).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with q hq
  dsimp only [gain]
  rw [show ν*q/2 = ν/2*q by ring,Real.mul_rpow hν.le hq.1.le,Real.mul_rpow (by positivity : 0 ≤ ν/2) hq.1.le]
  rfl

private theorem integral_gain_bound {ν s t h : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ h) :
    IntervalIntegrable (fun q => gain (ν*(t-q))) volume s t ∧
      (∫ q in s..t, gain (ν*(t-q))) ≤ ∫ q in (0:ℝ)..h, gain (ν*q) := by
  have h₀ : 0 ≤ t-s := sub_nonneg.mpr hst
  have hb := (gain_integrable hν h₀).symm.comp_sub_left t
  refine ⟨by simpa only [sub_sub_cancel,sub_zero] using hb,?_⟩
  rw [show (∫ q in s..t, gain (ν*(t-q))) = ∫ q in t-t..t-s, gain (ν*q) from
    intervalIntegral.integral_comp_sub_left (f := fun q => gain (ν*q)) t,sub_self]
  apply intervalIntegral.integral_mono_interval le_rfl h₀ (by linarith) _ (gain_integrable hν (hs.trans (hst.trans ht)))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with q hq
  exact gain_nn (mul_pos hν hq.1)

/-- Every positive-time compact interval of the original mild orbit has
uniformly bounded Fourier moments of every order. The induction moves
the left endpoint back before each half-derivative gain. -/
theorem fourierman_mild_wiener_moments (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    {ν h : ℝ} (hν : 0 < ν) (hh : 0 ≤ h) (f : G → V) (A U : FouriermanPath h (Lp V 1 μ))
    (hfree : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (hah : a ≤ h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a h,
      Integrable (fun ξ => fouriermanWienerWeight wave n ξ * ‖fouriermanUnweight U t ξ‖) μ ∧
        (∫ ξ, fouriermanWienerWeight wave n ξ * ‖fouriermanUnweight U t ξ‖ ∂μ) ≤ B := by
  induction n generalizing a with
  | zero =>
    have hc := (fourierman_unweight_continuousOn U).mono (show Icc a h ⊆ Ioc 0 h from fun t ht => ⟨ha.trans_le ht.1,ht.2⟩)
    obtain ⟨r,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hah) hc.norm
    refine ⟨_,norm_nonneg (fouriermanUnweight U r),fun t ht => ?_⟩
    simp only [fouriermanWienerWeight,pow_zero,one_mul,← L1.norm_eq_integral_norm]
    exact ⟨(L1.integrable_coeFn _).norm,hm ht⟩
  | succ n ih =>
    let s := a/2
    have hs : 0 < s := by dsimp [s]; positivity
    have hsa : s < a := by dsimp [s]; linarith
    have hsh := hsa.le.trans hah
    obtain ⟨B,hB,H⟩ := ih hs hsh
    let K := ∫ q in (0:ℝ)..h, gain (ν*q)
    let L := 1+(ν*s)^(-(1/4:ℝ))
    have Lpos : 0 ≤ L := by dsimp [L]; positivity
    have Kpos : 0 ≤ K := intervalIntegral.integral_nonneg hh (fun q hq => by
      have hq0 := mul_nonneg hν.le hq.1
      unfold gain
      positivity)
    refine ⟨L*B + K*(B*B),add_nonneg (mul_nonneg Lpos hB) (mul_nonneg Kpos (mul_nonneg hB hB)),fun t ht => ?_⟩
    have hst := hsa.trans_le ht.1
    let S : Ioc (0:ℝ) h := ⟨s,hs,hsh⟩
    let T : Ioc (0:ℝ) h := ⟨t,hs.trans hst,ht.2⟩
    let J := fouriermanLaggedConvection μ wave hw hν t (fouriermanUnweight U) (fouriermanUnweight U)
    have hstν := mul_pos hν (sub_pos.mpr hst)
    have hi := (fourierman_elapsed_duhamel μ wave hw hν hh U U T).1.mono_set' (c := s) (d := t)
      (by rw [uIoc_of_le hst.le,uIoc_of_le T.property.1.le]; exact Ioc_subset_Ioc_left hs.le)
    have shift := fourierman_mild_time_shift μ wave hw hν hh f A U hfree hfix S T hst.le
    have init := H s ⟨le_rfl,hsh⟩
    apply untruncate μ wave hw (n+1)
    intro N
    let D := trunc μ wave hw (n+1) N
    have heat_le : ‖D (fouriermanHeatPropagator μ wave hw (ν*(t-s)) hstν.le (fouriermanUnweight U s))‖ ≤ L*B := by
      apply (trunc_free μ wave hw n N hstν _ init.1).trans
      apply mul_le_mul _ init.2 (integral_nonneg (fun _ => mul_nonneg (w_nonneg wave _ _) (norm_nonneg _))) Lpos
      apply add_le_add le_rfl
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hν hs)
        (mul_le_mul_of_nonneg_left (by dsimp [s]; linarith [ht.1]) hν.le) (by norm_num)
    have hg := integral_gain_bound hν hs.le hst.le ht.2
    have duhamel_le : ‖D (∫ r in s..t, J r)‖ ≤ K*(B*B) := by
      rw [← D.intervalIntegral_comp_comm (f := J) hi]
      refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun r => gain (ν*(t-r))*(B*B)) hst.le ?_
        (hg.1.mul_const _)).trans ?_
      · filter_upwards [volume.ae_ne t] with r hr hmem
        have hrs := hmem.1
        have hrt := lt_of_le_of_ne hmem.2 hr
        have positive := mul_pos hν (sub_pos.mpr hrt)
        have hF := H r ⟨hrs.le,hrt.le.trans ht.2⟩
        dsimp only [J,fouriermanLaggedConvection]
        rw [dif_pos hrt]
        apply (trunc_nonlinear μ wave hw n N hsub positive _ _ hF.1 hF.1).trans
        exact mul_le_mul_of_nonneg_left (mul_le_mul hF.2 hF.2 (integral_nonneg fun ξ =>
          mul_nonneg (w_nonneg wave _ _) (norm_nonneg _)) hB) (gain_nn positive)
      · rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right hg.2 (mul_nonneg hB hB)
    change ‖D (fouriermanUnweight U T.val)‖ ≤ _
    rw [shift,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add heat_le duhamel_le)

end Heat

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_mild_time_shift
#print axioms Mejor.Fourierman.fourierman_mild_wiener_moments
