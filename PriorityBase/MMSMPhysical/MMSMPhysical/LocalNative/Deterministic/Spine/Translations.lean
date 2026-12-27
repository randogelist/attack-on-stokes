import MMSMPhysical.LocalNative.Deterministic.Spine.Lift

/-! The Fourier phase preserves conjugate symmetry. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}
open scoped ComplexConjugate InnerProductSpace

namespace Translation
variable (M : Chart d Ω)

def χ (a : Fin d → ℝ) (k : Ω) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, M.k k j * a j : ℝ) : ℂ))

theorem unit (a : Fin d → ℝ) (k : Ω) : ‖χ M a k‖ = 1 := by
  simp [χ,Complex.norm_exp]

variable {M} (P : ProductFacts M)

include P in
theorem meas (a : Fin d → ℝ) : Measurable (χ M a) := by
  have hm (j : Fin d) : Measurable (fun k => M.k k j) := by
    have h := Complex.continuous_re.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) j).measurable.comp P.measurable)
    simpa [wave,Function.comp_def] using h
  unfold χ
  fun_prop

include P in
theorem symm (a : Fin d → ℝ) (k : Ω) : χ M a (-k) = conj (χ M a k) := by
  have he (j : Fin d) : M.k (-k) j = -M.k k j := by
    have h := congrArg (fun x : Fiber d => (x j).re) (P.odd k)
    simpa [wave] using h
  simp [χ,he,neg_mul,Finset.sum_neg_distrib,← Complex.exp_conj]

theorem symbol (P : ProductFacts M) (a : Fin d → ℝ) : MemLp (χ M a) ∞ M.μ :=
  memLp_top_of_bound (meas P a).aestronglyMeasurable 1
    (.of_forall fun k => (unit M a k).le)

def raw (a : Fin d → ℝ) : M.Full →L[ℝ] M.Full :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := Fiber d)).holderL M.μ ∞ 2 2
    ((symbol P a).toLp (χ M a))

theorem raw_ae (a : Fin d → ℝ) (x : M.Full) :
    ∀ᵐ k ∂M.μ, raw P a x k = χ M a k • x k := by
  have he := (ContinuousLinearMap.lsmul ℝ ℂ (E := Fiber d)).coeFn_holder
    (r := 2) ((symbol P a).toLp (χ M a)) x
  filter_upwards [he,(symbol P a).coeFn_toLp] with k h hk
  exact h.trans (by rw [hk]; rfl)

def op (a : Fin d → ℝ) : M.X →L[ℝ] M.X :=
  (raw P a).restrict (fun x hx => by
    have h := raw_ae P a x
    filter_upwards [hx,h,M.reflect h] with k g h₁ h₂
    rw [h₁,h₂,symm P]
    refine ⟨fun j => ?_,?_,fun hz => ?_⟩
    · simp [g.1 j]
    · simp only [PiLp.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm (↑(M.k k _) : ℂ) (χ M a k),← Finset.mul_sum,g.2.1,mul_zero]
    · rw [g.2.2 hz,smul_zero])

theorem op_ae (a : Fin d → ℝ) (x : M.X) :
    ∀ᵐ k ∂M.μ, (op P a x).val k = χ M a k • x.val k := raw_ae P a x.val

theorem bound (a : Fin d → ℝ) (x : M.X) : ‖op P a x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  apply M.scale_bound _ _ zero_le_one
  filter_upwards [op_ae P a x] with k h
  rw [h,norm_smul,unit]

theorem strong (x : M.X) : Continuous (fun a => op P a x) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let err (b : Fin d → ℝ) (k : Ω) := ‖χ M b k - χ M a k‖ ^ 2 * ‖x.val k‖ ^ 2
  have he (b) : ‖op P b x - op P a x‖ ^ 2 = ∫ k, err b k ∂M.μ := by
    change ‖(op P b x).val - (op P a x).val‖ ^ 2 = _
    rw [M.norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (op P b x).val (op P a x).val,
      op_ae P b x,op_ae P a x] with k h h₁ h₂
    rw [h,Pi.sub_apply,h₁,h₂,← sub_smul,norm_smul,mul_pow]
  have hm (b) : AEStronglyMeasurable (err b) M.μ := by
    have hu := meas P a
    have hv := meas P b
    have hw := (Lp.stronglyMeasurable x.val).measurable
    exact (show Measurable (err b) from by unfold err; fun_prop).aestronglyMeasurable
  have hb (b) : ∀ᵐ k ∂M.μ, ‖err b k‖ ≤ 4 * ‖x.val k‖ ^ 2 := by
    apply Filter.Eventually.of_forall
    intro k
    have h : ‖χ M b k - χ M a k‖ ≤ 2 := by
      simpa only [unit,one_add_one_eq_two] using norm_sub_le (χ M b k) (χ M a k)
    rw [Real.norm_of_nonneg (show 0 ≤ err b k by unfold err; positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (χ M b k - χ M a k)] :
      ‖χ M b k - χ M a k‖ ^ 2 ≤ 4) (sq_nonneg _)
  have hc : ∀ᵐ k ∂M.μ, Tendsto (fun b => err b k) (𝓝 a) (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro k
    have h : Continuous (fun b => err b k) := by unfold err χ; fun_prop
    simpa [err] using h.tendsto a
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := M.μ)
    (F := err) (f := fun _ => 0) (fun k => 4 * ‖x.val k‖ ^ 2) (.of_forall hm) (.of_forall hb)
    (((Lp.memLp x.val).integrable_norm_pow (p := 2) (by decide)).const_mul 4) hc
  change Tendsto (fun b => op P b x) (𝓝 a) (𝓝 (op P a x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  simpa only [integral_zero,Real.sqrt_zero,← he,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using hs

theorem joint : Continuous (fun p : (Fin d → ℝ) × M.X => op P p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let v (q : (Fin d → ℝ) × M.X) := op P q.1 (q.2 - p.2)
  have hz : Tendsto v (𝓝 p) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : Continuous (fun q : (Fin d → ℝ) × M.X => ‖q.2 - p.2‖) := by fun_prop
    apply squeeze_zero (fun q => norm_nonneg (v q)) (fun q => bound P q.1 (q.2-p.2))
    simpa only [sub_self,norm_zero] using h.tendsto p
  have hc := ((strong P p.2).comp continuous_fst).tendsto p
  change Tendsto (fun q : (Fin d → ℝ) × M.X => op P q.1 q.2) (𝓝 p) (𝓝 (op P p.1 p.2))
  simpa only [v,Function.comp_def,map_sub,sub_add_cancel,zero_add] using hz.add hc

def translate (a : Fin d → ℝ) : Paths M →L[ℝ] Paths M :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ⟨fun t => op P a (x t),(op P a).continuous.comp x.continuous⟩
       map_add' := fun x y => ContinuousMap.ext fun t => map_add (op P a) (x t) (y t)
       map_smul' := fun r x => ContinuousMap.ext fun t => map_smul (op P a) r (x t) }
      : Paths M →ₗ[ℝ] Paths M) 1 (by
        intro x
        rw [one_mul]
        apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
        intro t
        exact (bound P a (x t)).trans (x.norm_coe_le_norm t))

theorem continuous_translate (x : Paths M) : Continuous (fun a => translate P a x) := by
  have hi : Continuous (id : (Fin d → ℝ) → (Fin d → ℝ)) := continuous_id
  have hc := (joint P).comp (hi.prodMap x.continuous)
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (Fin d → ℝ) × UnitTime => op P p.1 (x p.2))
  exact hc

def AdditiveWave (M : Chart d Ω) : Prop := ∀ z w j, M.k (z-w) j = M.k z j - M.k w j

theorem periodic_wave (d : ℕ) : AdditiveWave (lattice d) := by
  intro z w j
  simp [lattice,mul_sub]

theorem whole_wave (d : ℕ) : AdditiveWave (angular d) := by
  intro z w j
  rfl

theorem χ_split (h : AdditiveWave M) (a : Fin d → ℝ) (z w : Ω) :
    χ M a w * χ M a (z-w) = χ M a z := by
  unfold χ
  rw [← Complex.exp_add]
  simp_rw [h z w,sub_mul,Finset.sum_sub_distrib,Complex.ofReal_sub]
  congr 1
  ring

theorem covariance (h : AdditiveWave M) (a : Fin d → ℝ) (x y : M.X) :
    graphFlux P (op P a x) (op P a y) = op P a (graphFlux P x y) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [graphFlux_ae P (op P a x) (op P a y),op_ae P a (graphFlux P x y),
    graphFlux_ae P x y] with z hx ho hy
  rw [hx,ho,hy]
  have hi : (∫ w, productTransport M M.bessel M.bessel (op P a x) (op P a y) z w ∂M.μ) =
      χ M a z • (∫ w, productTransport M M.bessel M.bessel x y z w ∂M.μ) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [op_ae P a x,P.translates z _ (op_ae P a y)] with w h₁ h₂
    unfold productTransport
    rw [h₁,h₂,smul_comm (inputWeight d M.bessel w) (χ M a w),
      smul_comm (inputWeight d M.bessel (z-w)) (χ M a (z-w)),inner_smul_right,
      smul_smul,smul_smul,← χ_split h a z w]
    congr 1
    ring
  unfold productCoeff
  rw [hi,map_smul,smul_comm]

theorem block_covariance (h : AdditiveWave M) (hd : 2 ≤ d) (a : Fin d → ℝ)
    (ν : MMSM.RealViscosity) (δ r : ℝ) (hr : 0 ≤ r) (hl : r ≤ δ) (x y : M.X) :
    (mixedKernel P ν δ).P r (theta M (op P a x)) (op P a y) =
      op P a ((mixedKernel P ν δ).P r (theta M x) y) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [mixed_ae P ν δ r hr hl (theta M (op P a x)) (op P a y),
    op_ae P a ((mixedKernel P ν δ).P r (theta M x) y),mixed_ae P ν δ r hr hl (theta M x) y,
    op_ae P a (graphFlux P x y)] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,mixed_theta P (by omega),mixed_theta P (by omega),covariance P h,h₄,smul_comm]

theorem response (h : AdditiveWave M) (hd : 2 ≤ d) (a : Fin d → ℝ)
    (ν : MMSM.RealViscosity) {δ : ℝ} (hδ : 0 < δ) (x y : Paths M) :
    translate P a (graphQ P ν δ x y) = graphQ P ν δ (translate P a x) (translate P a y) := by
  let H := mixedKernel P ν δ
  apply ContinuousMap.ext
  intro t
  change op P a ((show H.Path from H.Q δ (thetaPath M x) y) t) =
    (show H.Path from H.Q δ (thetaPath M (translate P a x)) (translate P a y)) t
  rw [H.Q_apply hδ,H.Q_apply hδ,← (op P a).intervalIntegral_comp_comm (H.integrable hδ _ _ t)]
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le zero_le_one] at hq
  have ht := t.property.1
  have h₀ : 0 ≤ δ*t.val*q^4 := by positivity
  have h₁ : δ*t.val*q^4 ≤ δ :=
    (mul_le_of_le_one_right (mul_nonneg hδ.le ht) (pow_le_one₀ hq.1 hq.2)).trans
      (mul_le_of_le_one_right hδ.le t.property.2)
  let r := earlier t q
  change op P a ((4/q : ℝ) • H.P (δ*t.val*q^4) (theta M (x r)) (y r)) =
    (4/q : ℝ) • H.P (δ*t.val*q^4) (theta M (op P a (x r))) (op P a (y r))
  rw [map_smul]
  exact congrArg ((4/q : ℝ) • ·) (block_covariance P h hd a ν δ _ h₀ h₁ _ _).symm

def freeL (M : Chart d Ω) (ν : MMSM.RealViscosity) (δ : ℝ) : M.X →L[ℝ] Paths M :=
  LinearMap.mkContinuous
    ({ toFun := heatPath M ν δ
       map_add' := fun x y => ContinuousMap.ext fun t => map_add (M.S ν (δ*t.val)) x y
       map_smul' := fun c x => ContinuousMap.ext fun t => map_smul (M.S ν (δ*t.val)) c x }
      : M.X →ₗ[ℝ] Paths M) 1 (by
        intro x
        rw [one_mul]
        apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
        intro t
        exact M.S_bound ν _ _)

theorem heat_eq (a : Fin d → ℝ) (ν : MMSM.RealViscosity) (δ : ℝ) (x : M.X) :
    translate P a (heatPath M ν δ (M.half x)) = freeL M ν δ (M.half (op P a x)) := by
  apply ContinuousMap.ext
  intro t
  change op P a (M.S ν (δ*t.val) (M.half x)) = M.S ν (δ*t.val) (M.half (op P a x))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [op_ae P a (M.S ν (δ*t.val) (M.half x)),M.S_ae ν (δ*t.val) (M.half x),
    M.half_ae x,M.S_ae ν (δ*t.val) (M.half (op P a x)),M.half_ae (op P a x),
    op_ae P a x] with k h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆,smul_comm (χ M a k),smul_comm (χ M a k)]

def SmoothSeed (P : ProductFacts M) : Prop :=
  ∀ x ∈ M.smoothCore, ContDiff ℝ ∞ (fun a => op P a x)

def facts (h : AdditiveWave M) (hd : 2 ≤ d) (hs : SmoothSeed P)
    (ν : MMSM.RealViscosity) (δ : ℝ) (hδ : 0 < δ) : PhaseFacts P ν δ where
  translate := translate P
  at_time a x t := (M.encode_eq _ _ (op_ae P a (x t))).symm
  ae a x t := op_ae P a (x t)
  cont := continuous_translate P
  heat := by
    intro b hb
    simp_rw [heat_eq]
    exact (freeL M ν δ).contDiff.comp (M.half.contDiff.comp (hs b hb))
  product a x y := response P h hd a ν hδ x y

end Translation
end MMSMPhysical.LocalNative.Deterministic
end
