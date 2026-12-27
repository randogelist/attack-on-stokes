import MMSMPhysical.LocalNative.Deterministic.Spine.ProductsScalar

/-!
P1, vector part. Work with the actual ordered transport before Leray
projection. The almost-everywhere integrability assertion concerns
this unprojected integrand, even when the projection annihilates it.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

def wave (M : Chart d Ω) (z : Ω) : Fiber d :=
  WithLp.toLp 2 fun j => (M.k z j : ℂ)

abbrev productProjection (k : Fiber d) := (ℂ ∙ k)ᗮ.starProjection

theorem productProjection_formula (k a : Fiber d) :
    productProjection k a = a - (⟪k,a⟫_ℂ / ((‖k‖^2 : ℝ) : ℂ)) • k := by
  rw [productProjection, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton] <;> rfl

theorem wave_dot (M : Chart d Ω) (z : Ω) (a : Fiber d) :
    ⟪wave M z,a⟫_ℂ = ∑ j, (M.k z j : ℂ) * a j := by
  simp [PiLp.inner_apply, RCLike.inner_apply, wave, mul_comm]

def inputWeight (d : ℕ) (l : Ω → ℝ) (w : Ω) := (Real.sqrt (l w ^ (d - 1)))⁻¹
def outputWeight (d : ℕ) (o : Ω → ℝ) (z : Ω) := Real.sqrt (o z ^ (d - 2)) / o z

def productTransport (M : Chart d Ω) (l r : Ω → ℝ) (x y : M.X) (z w : Ω) : Fiber d :=
  (Complex.I * ⟪wave M z, inputWeight d l w • x.val w⟫_ℂ) •
    (inputWeight d r (z-w) • y.val (z-w))

def productCoeff (M : Chart d Ω) (l r o : Ω → ℝ) (x y : M.X) (z : Ω) : Fiber d :=
  outputWeight d o z • productProjection (wave M z)
    (∫ w, productTransport M l r x y z w ∂M.μ)

def productKernel (M : Chart d Ω) (l r o : Ω → ℝ) (z w : Ω) : ℝ≥0∞ :=
  ‖outputWeight d o z‖ₑ * ‖wave M z‖ₑ * ‖inputWeight d l w‖ₑ *
    ‖inputWeight d r (z-w)‖ₑ

/-- The extra chart facts used in P1. The last three fields concern
scalar frequency weights only. They are separate obligations for each
physical chart. No field mentions a velocity or a bilinear map. -/
structure ProductFacts (M : Chart d Ω) : Prop where
  sf : SFinite M.μ
  madd : MeasurableAdd₂ Ω
  mneg : MeasurableNeg Ω
  right : M.μ.IsAddRightInvariant
  left : M.μ.IsAddLeftInvariant
  neg : M.μ.IsNegInvariant
  measurable : Measurable (wave M)
  odd : ∀ z, wave M (-z) = -wave M z
  radius : ∀ z, ‖wave M z‖ = M.ρ z
  homogeneous : ProductIntegral.RowColumn M.μ (productKernel M M.ρ M.ρ M.ρ)
  mixed : ProductIntegral.RowColumn M.μ (productKernel M M.ρ M.bessel M.bessel)
  graph : ProductIntegral.RowColumn M.μ (productKernel M M.bessel M.bessel M.bessel)

variable {M : Chart d Ω} {l r o : Ω → ℝ}

theorem ProductFacts.translates (h : ProductFacts M) : Translates M := by
  letI := h.madd
  letI := h.mneg
  letI := h.left
  letI := h.neg
  intro z p h₀
  have pres : MeasurePreserving (fun w => z-w) M.μ M.μ := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left M.μ z).comp (Measure.measurePreserving_neg M.μ)
  exact pres.quasiMeasurePreserving.ae h₀

/-- A single proof will be specialized to three radius triples. -/
structure ProductCase (M : Chart d Ω) (l r o : Ω → ℝ) : Prop where
  facts : ProductFacts M
  lm : Measurable l
  rm : Measurable r
  om : Measurable o
  le : ∀ z, l (-z) = l z
  re : ∀ z, r (-z) = r z
  oe : ∀ z, o (-z) = o z
  pos : ∀ z, 0 < M.ρ z → 0 < o z
  geom : ProductIntegral.RowColumn M.μ (productKernel M l r o)

namespace ProductCase
open ProductIntegral
variable (h : ProductCase M l r o)

private theorem im {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (inputWeight d f) := by unfold inputWeight; fun_prop

private theorem om' {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (outputWeight d f) := by unfold outputWeight; fun_prop

include h in
theorem transport_meas (x y : M.X) :
    Measurable (Function.uncurry (productTransport M l r x y)) := by
  letI := h.facts.madd
  letI := h.facts.mneg
  have fst : Measurable (fun p : Ω × Ω => p.1) := measurable_fst
  have snd : Measurable (fun p : Ω × Ω => p.2) := measurable_snd
  have sub : Measurable (fun p : Ω × Ω => p.1 - p.2) := fst.sub snd
  have hx : Measurable (fun p : Ω × Ω => inputWeight d l p.2 • x.val p.2) :=
    ((im (d := d) h.lm).smul (Lp.stronglyMeasurable x.val).measurable).comp snd
  have hy : Measurable (fun p : Ω × Ω =>
      inputWeight d r (p.1-p.2) • y.val (p.1-p.2)) :=
    ((im (d := d) h.rm).smul (Lp.stronglyMeasurable y.val).measurable).comp sub
  have hi : Measurable (fun p : Ω × Ω =>
      ⟪wave M p.1, inputWeight d l p.2 • x.val p.2⟫_ℂ) :=
    (continuous_inner (𝕜 := ℂ)).measurable.comp ((h.facts.measurable.comp fst).prodMk hx)
  have hI : Measurable (fun _ : Ω × Ω => Complex.I) := measurable_const
  exact (hI.mul hi).smul hy

include h in
theorem coeff_meas (x y : M.X) :
    Measurable (productCoeff M l r o x y) := by
  letI := h.facts.sf
  have hc : Measurable (fun z => ∫ w, productTransport M l r x y z w ∂M.μ) :=
    (h.transport_meas x y).stronglyMeasurable.integral_prod_right'.measurable
  have hk := h.facts.measurable
  unfold productCoeff
  simp_rw [productProjection_formula]
  apply (om' (d := d) h.om).smul
  exact hc.sub ((((continuous_inner (𝕜 := ℂ)).measurable.comp (hk.prodMk hc)).div
    (Complex.continuous_ofReal.measurable.comp (hk.norm.pow_const 2))).smul hk)

def envelope (M : Chart d Ω) (l r o : Ω → ℝ) (x y : M.X) :=
  convolutionPart M.μ (productKernel M l r o) (fun w => ‖x.val w‖ₑ) (fun w => ‖y.val w‖ₑ)

include h in
theorem envelope_meas (x y : M.X) : Measurable (envelope M l r o x y) := by
  letI := h.facts.sf
  letI := h.facts.madd
  letI := h.facts.mneg
  have hm : Measurable (Function.uncurry (productKernel M l r o)) := by
    exact ((((om' (d := d) h.om).enorm.comp measurable_fst).mul
      (h.facts.measurable.enorm.comp measurable_fst)).mul
      ((im (d := d) h.lm).enorm.comp measurable_snd)).mul
      ((im (d := d) h.rm).enorm.comp (measurable_fst.sub measurable_snd))
  exact measurablePart hm (Lp.stronglyMeasurable x.val).measurable.enorm
    (Lp.stronglyMeasurable y.val).measurable.enorm

private theorem mass_enorm (x : M.X) :
    (∫⁻ w, ‖x.val w‖ₑ^2 ∂M.μ) = ENNReal.ofReal (‖x‖^2) := by
  rw [M.mass]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

include h in
theorem energy :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : M.X,
    (∫⁻ z, (envelope M l r o x y z)^2 ∂M.μ) ≤ ENNReal.ofReal ((D * ‖x‖ * ‖y‖)^2) := by
  letI := h.facts.sf
  letI := h.facts.madd
  letI := h.facts.mneg
  letI := h.facts.left
  letI := h.facts.right
  letI := h.facts.neg
  obtain ⟨D,hD,he⟩ := estimate h.geom
  refine ⟨D,hD,fun x y => ?_⟩
  have ht := he (fun w => ‖x.val w‖ₑ) (fun w => ‖y.val w‖ₑ) (Lp.stronglyMeasurable x.val).measurable.enorm
    (Lp.stronglyMeasurable y.val).measurable.enorm
  rw [mass_enorm x, mass_enorm y] at ht
  rw [mul_pow, mul_pow, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact ht

theorem weighted_integral (x y : M.X) (z : Ω) :
    ‖outputWeight d o z‖ₑ * (∫⁻ w, ‖productTransport M l r x y z w‖ₑ ∂M.μ) ≤
      envelope M l r o x y z := by
  rw [← lintegral_const_mul' _ _ (by simp : ‖outputWeight d o z‖ₑ ≠ ⊤)]
  unfold envelope convolutionPart
  apply lintegral_mono
  intro w
  have hb : ‖⟪wave M z, inputWeight d l w • x.val w⟫_ℂ‖ₑ ≤
      ‖wave M z‖ₑ * ‖inputWeight d l w • x.val w‖ₑ := by
    simpa only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] using
      ENNReal.ofReal_le_ofReal (norm_inner_le_norm (𝕜 := ℂ) (wave M z) (inputWeight d l w • x.val w))
  change ‖outputWeight d o z‖ₑ * ‖productTransport M l r x y z w‖ₑ ≤
    ‖x.val w‖ₑ * ‖y.val (z-w)‖ₑ * productKernel M l r o z w
  have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I]; simp
  rw [productTransport, enorm_smul, enorm_mul, hI, one_mul]
  have step := mul_le_mul_right (mul_le_mul_left hb ‖inputWeight d r (z-w) • y.val (z-w)‖ₑ)
    ‖outputWeight d o z‖ₑ
  refine step.trans_eq ?_
  simp only [productKernel, enorm_smul]
  ac_rfl

theorem coeff_le (x y : M.X) (z : Ω) :
    ‖productCoeff M l r o x y z‖ₑ ≤ envelope M l r o x y z := by
  rw [productCoeff, enorm_smul]
  apply le_trans _ (weighted_integral x y z)
  have hp := ENNReal.ofReal_le_ofReal ((ℂ ∙ wave M z)ᗮ.norm_starProjection_apply_le
    (∫ w, productTransport M l r x y z w ∂M.μ))
  simp only [ofReal_norm] at hp
  exact mul_le_mul_right (hp.trans (enorm_integral_le_lintegral_enorm _)) _

section Integrability
set_option maxHeartbeats 3000000

private theorem integrable_of_weighted {Y : Type} [NormedAddCommGroup Y]
    {μ : Measure Ω} {g : Ω → Y} {a b : ℝ≥0∞}
    (hg : AEStronglyMeasurable g μ) (ha : a ≠ 0) (hb : b < ⊤)
    (hw : a * (∫⁻ w, ‖g w‖ₑ ∂μ) ≤ b) : Integrable g μ := by
  refine ⟨hg,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  apply lt_top_iff_ne_top.mpr
  intro heq
  rw [heq,ENNReal.mul_top ha] at hw
  exact (not_le_of_gt hb) hw

include h in
private theorem envelope_finite (x y : M.X) :
    ∀ᵐ z ∂M.μ, envelope M l r o x y z < ⊤ := by
  obtain ⟨D,_,he⟩ := h.energy
  have ht : (∫⁻ z, (envelope M l r o x y z)^2 ∂M.μ) < ⊤ :=
    (he x y).trans_lt ENNReal.ofReal_lt_top
  have hm : Measurable (fun z => (envelope M l r o x y z)^2) :=
    (h.envelope_meas x y).pow_const 2
  filter_upwards [ae_lt_top hm ht.ne] with z hz
  exact (ENNReal.pow_lt_top_iff.mp hz).resolve_right (by decide)

include h in
private theorem slice_meas (x y : M.X) (z : Ω) :
    Measurable (productTransport M l r x y z) := by
  have hz : Measurable (fun w : Ω => (z,w)) := measurable_const.prodMk measurable_id
  exact (h.transport_meas x y).comp hz

include h in
private theorem positive_output (z : Ω) (h0 : M.ρ z ≠ 0) :
    ‖outputWeight d o z‖ₑ ≠ 0 := by
  have ho := h.pos z (lt_of_le_of_ne (M.nonneg z) (Ne.symm h0))
  unfold outputWeight
  exact enorm_ne_zero.mpr
    (div_ne_zero (Real.sqrt_pos.mpr (pow_pos ho (d-2))).ne' ho.ne')

include h in
theorem integrable (x y : M.X) : ∀ᵐ z ∂M.μ, Integrable (productTransport M l r x y z) M.μ := by
  filter_upwards [h.envelope_finite x y] with z hz
  by_cases h0 : M.ρ z = 0
  · have hk := norm_eq_zero.mp ((h.facts.radius z).trans h0)
    have hz' : productTransport M l r x y z = (fun _ => 0) := by
      funext w
      simp [productTransport, hk]
    rw [hz']
    exact integrable_zero Ω (Fiber d) M.μ
  exact integrable_of_weighted (g := productTransport M l r x y z) (μ := M.μ)
    (h.slice_meas x y z).aestronglyMeasurable
    (h.positive_output z h0) hz (weighted_integral (l := l) (r := r) (o := o) x y z)

end Integrability
end ProductCase

end MMSMPhysical.LocalNative.Deterministic
end

