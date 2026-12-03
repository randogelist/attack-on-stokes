import PriorityIdentities.FouriermanUniformTrace
import PriorityIdentities.FouriermanSolenoidalRestart

namespace Mejor.Fourierman
open MeasureTheory Set Filter FourierTransform UnitAddTorus
open scoped ENNReal FourierTransform Topology InnerProductSpace BoundedContinuousFunction
noncomputable section
variable {d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin d)

section Symbol
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def pressureSymbol (w a b : E) : ℂ :=
  -(inner ℂ w a * inner ℂ w b / ((‖w‖ ^ 2 : ℝ) : ℂ))

private theorem pressureSymbol_bound (w a b : E) : ‖pressureSymbol w a b‖ ≤ ‖a‖ * ‖b‖ := by
  by_cases hw : w = 0
  · simp [pressureSymbol,hw]
    positivity
  have hn := norm_pos_iff.mpr hw
  rw [pressureSymbol,norm_neg,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  calc
    _ ≤ (‖w‖*‖a‖) * (‖w‖*‖b‖) := mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem pressureSymbol_split (w a b : E) :
    (Complex.I * inner ℂ w a) • (ℂ ∙ w)ᗮ.starProjection b =
      (Complex.I * inner ℂ w a) • b + (Complex.I * pressureSymbol w a b) • w := by
  rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  unfold pressureSymbol
  ring_nf
  congr 1

end Symbol

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- Scalar Fourier pressure of two Wiener velocities. The choice at zero
wavevector is zero, with the denominator interpreted in the scalar field. -/
def fouriermanPressureAmplitude (μ : Measure G) (wave : G → EuclideanSpace ℂ (Fin d))
    (f g : G → V) (ξ : G) : ℂ :=
  ∫ y, pressureSymbol (wave ξ) (f y) (g (ξ-y)) ∂μ

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem fourierman_pressure_zero_mode (μ : Measure G) (wave : G → EuclideanSpace ℂ (Fin d))
    (f g : G → V) (ξ : G) (hz : wave ξ = 0) : fouriermanPressureAmplitude μ wave f g ξ = 0 := by
  simp [fouriermanPressureAmplitude,pressureSymbol,hz]

/-- The order-zero pressure multiplier has Wiener norm at most the product
of the velocity Wiener norms, also for the undamped pressure. -/
theorem fourierman_pressure_L1 (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave) (F H : Lp V 1 μ) :
    Integrable (fouriermanPressureAmplitude μ wave F H) μ ∧
    (∫ ξ, ‖fouriermanPressureAmplitude μ wave F H ξ‖ ∂μ) ≤ ‖F‖ * ‖H‖ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let B := convolution (fun y => ‖F y‖) (fun y => ‖H y‖) L μ
  have hf := (L1.integrable_coeFn F).norm
  have hg := (L1.integrable_coeFn H).norm
  have hB : Integrable B μ := hf.integrable_convolution L hg
  have hm : StronglyMeasurable (fun z : G × G => pressureSymbol (wave z.1) (F z.2) (H (z.1-z.2))) := by
    apply Measurable.stronglyMeasurable
    unfold pressureSymbol
    fun_prop (disch := exact (Lp.stronglyMeasurable _).measurable)
  have he : ∀ᵐ ξ ∂μ, ‖fouriermanPressureAmplitude μ wave F H ξ‖ ≤ B ξ := by
    filter_upwards [hf.ae_convolution_exists L hg] with ξ hi
    change Integrable (fun y => ‖F y‖ * ‖H (ξ-y)‖) μ at hi
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) hi (Eventually.of_forall fun y => pressureSymbol_bound _ _ _))
  have hi := hB.mono' hm.integral_prod_right'.aestronglyMeasurable he
  refine ⟨hi,(integral_mono_ae hi.norm hB he).trans_eq ?_⟩
  rw [L1.norm_eq_integral_norm F,L1.norm_eq_integral_norm H]
  exact integral_convolution L hf hg

/-- Every nonnegative submultiplicative frequency weight passes through the
order-zero pressure contraction. Both inputs can be different velocities. -/
theorem fourierman_pressure_weighted (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave) (F H : Lp V 1 μ)
    (w : G → ℝ) (hm : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hs : ∀ x y, w x ≤ w y * w (x-y))
    (hf : Integrable (fun y => w y * ‖F y‖) μ)
    (hg : Integrable (fun y => w y * ‖H y‖) μ) :
    Integrable (fun x => w x * ‖fouriermanPressureAmplitude μ wave F H x‖) μ ∧
      (∫ x, w x * ‖fouriermanPressureAmplitude μ wave F H x‖ ∂μ) ≤
        (∫ y, w y * ‖F y‖ ∂μ) * ∫ y, w y * ‖H y‖ ∂μ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let B := convolution (fun y => w y * ‖F y‖) (fun y => w y * ‖H y‖) L μ
  have hb : Integrable B μ := hf.integrable_convolution L hg
  have hP := (fourierman_pressure_L1 μ wave hw F H).1
  have he : ∀ᵐ x ∂μ, w x * ‖fouriermanPressureAmplitude μ wave F H x‖ ≤ B x := by
    filter_upwards [hf.ae_convolution_exists L hg] with x hi
    calc
      _ ≤ w x * ∫ y, ‖pressureSymbol (wave x) (F y) (H (x-y))‖ ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hn x)
      _ = ∫ y, w x * ‖pressureSymbol (wave x) (F y) (H (x-y))‖ ∂μ := (integral_const_mul _ _).symm
      _ ≤ B x := by
        apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => mul_nonneg (hn _) (norm_nonneg _))) hi
        apply Eventually.of_forall
        intro y
        calc
          _ ≤ (w y * w (x-y)) * (‖F y‖ * ‖H (x-y)‖) :=
            mul_le_mul (hs x y) (pressureSymbol_bound _ _ _) (norm_nonneg _) (mul_nonneg (hn _) (hn _))
          _ = _ := by change _ = (w y * ‖F y‖) * (w (x-y) * ‖H (x-y)‖); ring
  have ht : Integrable (fun x => w x * ‖fouriermanPressureAmplitude μ wave F H x‖) μ := by
    apply hb.mono' (hm.aestronglyMeasurable.mul hP.norm.aestronglyMeasurable)
    filter_upwards [he] with x hx
    simpa only [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (hn x) (norm_nonneg _))] using hx
  exact ⟨ht,(integral_mono_ae ht hb he).trans_eq (integral_convolution L hf hg)⟩

/-- At every positive heat lag the projected convection is the conservative
unprojected convection plus the Fourier gradient of this scalar pressure.
The identity also covers the zero frequency. -/
theorem fourierman_convection_pressure_split (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave) (F H : Lp V 1 μ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ ξ ∂μ, fouriermanHeatL1Bilinear μ wave hw b hb F H ξ =
      Real.exp (-b*‖wave ξ‖^2) •
        ((∫ y, (Complex.I * inner ℂ (wave ξ) (F y)) • H (ξ-y) ∂μ) +
          (Complex.I * fouriermanPressureAmplitude μ wave F H ξ) • wave ξ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hf := (L1.integrable_coeFn F).norm
  have hg := (L1.integrable_coeFn H).norm
  filter_upwards [fourierman_heatL1Bilinear_ae μ wave hw b hb F H,hf.ae_convolution_exists L hg] with ξ he hi
  change Integrable (fun y => ‖F y‖ * ‖H (ξ-y)‖) μ at hi
  let w := wave ξ
  have hF := (Lp.stronglyMeasurable F).measurable
  have hH := (Lp.stronglyMeasurable H).measurable
  have hP : Integrable (fun y => pressureSymbol w (F y) (H (ξ-y))) μ := by
    apply hi.mono' _ (Eventually.of_forall fun y => pressureSymbol_bound _ _ _)
    apply Measurable.aestronglyMeasurable
    unfold pressureSymbol
    fun_prop
  have hA : Integrable (fun y => (Complex.I * inner ℂ w (F y)) • H (ξ-y)) μ := by
    apply (hi.const_mul ‖w‖).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    apply Eventually.of_forall
    intro y
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  let e := (Complex.I • ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hB := e.integrable_comp hP
  rw [he]
  unfold fouriermanProjectedHeatConvolution
  rw [integral_smul]
  congr 1
  simp_rw [pressureSymbol_split]
  change (∫ y, (Complex.I * inner ℂ w (F y)) • H (ξ-y) + e (pressureSymbol w (F y) (H (ξ-y))) ∂μ) = _
  rw [integral_add hA hB,e.integral_comp_comm hP]
  rfl


/-- For the very same mild orbit coming out of the selected slice, both the
solenoidal constraint and the pressure decomposition hold at every positive
elapsed time, including on the far side of the old endpoint. -/
theorem fourierman_restart_pressure_momentum (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave) {ν h M : ℝ} (hν : 0 < ν)
    (hh : 0 ≤ h) (f : G → V) (hf : ∀ᵐ ξ ∂μ, (ℂ ∙ wave ξ)ᗮ.starProjection (f ξ) = f ξ)
    (A U : FouriermanPath h (Lp V 1 μ)) (hU : ‖U‖ ≤ 2*M)
    (hA : ∀ r : Ioc (0:ℝ) h, ⇑(A r) =ᵐ[μ] fun ξ => r.val^(1/4:ℝ) • (Real.exp (-(ν*r*‖wave ξ‖^2)) • f ξ))
    (hfix : U = A - fouriermanPathDuhamel μ wave hw hν hh U U)
    (t : Ioc (0:ℝ) h) :
    let F := fouriermanUnweight U t.val
    let p := fouriermanPressureAmplitude μ wave F F
    (∀ᵐ ξ ∂μ, (ℂ ∙ wave ξ)ᗮ.starProjection (F ξ) = F ξ) ∧ Integrable p μ ∧
      (∫ ξ, ‖p ξ‖ ∂μ) ≤ (t.val^(-(1/4:ℝ)) * (2*M))^2 ∧
      ∀ (b : ℝ) (hb : 0 < b), ∀ᵐ ξ ∂μ, fouriermanHeatL1Bilinear μ wave hw b hb F F ξ =
        Real.exp (-b*‖wave ξ‖^2) •
          ((∫ y, (Complex.I * inner ℂ (wave ξ) (F y)) • F (ξ-y) ∂μ) + (Complex.I * p ξ) • wave ξ) := by
  intro F p
  have hn : ‖F‖ ≤ t.val^(-(1/4:ℝ)) * (2*M) := by
    dsimp only [F,fouriermanUnweight]
    rw [dif_pos t.property,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg t.property.1.le _)]
    exact mul_le_mul_of_nonneg_left ((U.norm_coe_le_norm t).trans hU) (Real.rpow_nonneg t.property.1.le _)
  have hP := fourierman_pressure_L1 μ wave hw F F
  refine ⟨fourierman_mild_solenoidal μ wave hw hν hh f hf A U hA hfix t,hP.1,hP.2.trans ?_,
    fun _ hb => fourierman_convection_pressure_split μ wave hw F F hb⟩
  rw [← sq]
  exact pow_le_pow_left₀ (norm_nonneg F) hn 2

local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "K" => Fin d → ℤ
local notation "T" => UnitAddTorus (Fin d)

/-- Pressure synthesis on the whole space with the origin gauge. Both
terms are inverse transforms of the same integrable scalar amplitude. -/
theorem fourierman_euclidean_pressure_readout (F H : Lp V 1 (volume : Measure X)) :
    let a := fouriermanPressureAmplitude volume (fun ξ : X => fouriermanWave ξ.ofLp) F H
    ∃ p : X →ᵇ ℂ, p 0 = 0 ∧ (∀ x, p x = 𝓕⁻ a x - 𝓕⁻ a 0) ∧ ∀ x, ‖p x‖ ≤ 2*(‖F‖*‖H‖) := by
  intro a
  obtain ⟨hi,hb⟩ := fourierman_pressure_L1 volume (fun ξ : X => fouriermanWave ξ.ofLp)
    (by unfold fouriermanWave; fun_prop) F H
  let A : Lp ℂ 1 (volume : Measure X) := hi.toL1 a
  let R := Real.Lp.fourierTransformInv A
  have he (x : X) : R x = 𝓕⁻ a x :=
    (Real.Lp.fourierTransformInv_apply A x).trans (Real.fourierInv_congr_ae hi.coeFn_toL1 x)
  have hn (x : X) : ‖𝓕⁻ a x‖ ≤ ‖F‖*‖H‖ := by
    rw [Real.fourierInv_eq]
    apply (norm_integral_le_integral_norm _).trans
    simpa only [Circle.norm_smul] using hb
  refine ⟨R - BoundedContinuousFunction.const X (R 0),sub_self _,fun x => ?_,fun x => ?_⟩
  · exact congrArg₂ (· - ·) (he x) (he 0)
  · change ‖R x - R 0‖ ≤ _
    rw [he x,he 0,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hn x) (hn 0))

section TorusPressure
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The periodic pressure has a normally convergent scalar Fourier series
up to a spatial constant fixed by the Haar mean-zero gauge. -/
theorem fourierman_periodic_pressure_readout (F H : Lp V 1 (Measure.count : Measure K)) :
    let a := fouriermanPressureAmplitude Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ))) F H
    ∃ (p : C(T,ℂ)) (c : ℂ), (∫ x, p x) = 0 ∧
      ∀ x : T, HasSum (fun k : K => mFourier k x • a k) (p x + c) := by
  intro a
  obtain ⟨hi,_⟩ := fourierman_pressure_L1 Measure.count (fun k : K => fouriermanWave (fun j => (k j : ℝ)))
    (measurable_of_countable _) F H
  let A : Lp ℂ 1 (Measure.count : Measure K) := hi.toL1 a
  let R : C(T,ℂ) := fouriermanPeriodicSynthesis A
  let c := ∫ x, R x
  refine ⟨R - ContinuousMap.const T c,c,?_,fun x => ?_⟩
  · change (∫ x, R x - c) = 0
    rw [integral_sub (R.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const c)]
    simp [c]
  · change HasSum _ (R x - c + c)
    rw [sub_add_cancel]
    apply (fourierman_periodic_synthesis_hasSum A x).congr_fun
    intro k
    rw [show A k = a k from Measure.ae_count_iff.mp hi.coeFn_toL1 k]

end TorusPressure

end
end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_pressure_L1
#print axioms Mejor.Fourierman.fourierman_convection_pressure_split
#print axioms Mejor.Fourierman.fourierman_euclidean_pressure_readout
#print axioms Mejor.Fourierman.fourierman_periodic_pressure_readout
#print axioms Mejor.Fourierman.fourierman_restart_pressure_momentum

#print axioms Mejor.Fourierman.fourierman_pressure_weighted
