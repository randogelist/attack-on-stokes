import MMSMPhysical.LocalNative.Deterministic.PW.Spine.InitialTransform

/-! P17. A bounded evaluator on the lifted chart, obtained by pairing
the translated coordinates against one square-integrable inverse weight. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform ComplexConjugate Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 100000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open AttackOnStokes.Bridges.EuclideanSobolev
variable {d : ℕ}

namespace AngularEvaluation

def factor (k : Space d) : ℝ :=
  ((angular d).bessel ((2 * π) • k) ^ (d + 2))⁻¹ *
    (Real.sqrt ((angular d).bessel ((2 * π) • k) ^ d))⁻¹

/-- The extra high-order weight already gives an L² multiplier.
The Bessel factor converting chart values to velocity is contractive. -/
theorem kernel_mem (d : ℕ) : MemLp (fun k : Space d => (factor k : ℂ)) 2 volume := by
  let q := d + 2
  let invw := fun k : Space d => (1 + ‖k‖ ^ 2) ^ (-(q : ℝ) / 2)
  have hi : MemLp invw 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (by apply Measurable.aestronglyMeasurable; dsimp [invw]; fun_prop)).mpr
    have hg : (Module.finrank ℝ (Space d) : ℝ) < 2 * q := by simp [q,Space]; linarith
    apply (integrable_rpow_neg_one_add_norm_sq hg (μ := volume)).congr
    filter_upwards with k
    have hp : 0 ≤ 1 + ‖k‖ ^ 2 := by positivity
    simp only [invw, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp _)]
    rw [← Real.rpow_mul_natCast hp]
    congr 1
    push_cast
    ring
  have hm : Measurable (fun k : Space d => (factor k : ℂ)) := by
    unfold factor Chart.bessel
    change Measurable (fun k : Space d => (((Real.sqrt (1 + ‖(2 * π) • k‖ ^ 2) ^
      (d + 2))⁻¹ * (Real.sqrt (Real.sqrt (1 + ‖(2 * π) • k‖ ^ 2) ^ d))⁻¹ : ℝ) : ℂ))
    fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with k
  let b := (angular d).bessel ((2 * π) • k)
  have hb : 1 ≤ b := (angular d).one_le_bessel _
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have h0 : 1 + ‖k‖ ^ 2 ≤ b ^ 2 := by
    rw [show b ^ 2 = weight k from Cycles.bessel_sq k,weight]
    exact add_le_add (le_refl 1) (le_mul_of_one_le_left (sq_nonneg ‖k‖)
      AttackOnStokes.Bridges.FourierScale.one_le_four_pi_sq)
  have h1 : (1 + ‖k‖ ^ 2) ^ ((q : ℝ) / 2) ≤ b ^ q := by
    have h := Real.sqrt_le_sqrt h0
    rw [Real.sqrt_sq hb'.le] at h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h q
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
      show 1 / 2 * (q : ℝ) = (q : ℝ) / 2 by ring] at hh
    exact hh
  have h2 : 1 ≤ Real.sqrt (b ^ d) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ b ^ d from one_le_pow₀ hb)
  change ‖(((b ^ q)⁻¹ * (Real.sqrt (b ^ d))⁻¹ : ℝ) : ℂ)‖ ≤
    (1 + ‖k‖ ^ 2) ^ (-(q : ℝ) / 2)
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),neg_div,Real.rpow_neg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ (b ^ q)⁻¹)
    (inv_le_one_of_one_le₀ h2)).trans (inv_anti₀ (by positivity) h1)

def kernel (d : ℕ) : Scalar d := (kernel_mem d).toLp _

def project (i : Fin d) : Fiber d →L[ℝ] ℂ :=
  (EuclideanSpace.proj i : Fiber d →L[ℂ] ℂ).restrictScalars ℝ

def coord (i : Fin d) : (angular d).X →L[ℝ] Scalar d :=
  ((project i).compLpL 2 volume).comp
    ((Lp.compMeasurePreservingₗᵢ ℝ _ (Cycles.toAngular d)).toContinuousLinearMap.comp
      (angular d).carrier.subtypeL)

theorem coord_ae (i : Fin d) (z : (angular d).X) :
    ∀ᵐ k : Space d ∂volume, coord i z k = z.val ((2 * π) • k) i := by
  let y := Lp.compMeasurePreserving _ (Cycles.toAngular d) z.val
  filter_upwards [(project i).coeFn_compLpL y,Lp.coeFn_compMeasurePreserving z.val
    (Cycles.toAngular d)] with k h hy
  exact h.trans (congrArg (project i) hy)

def extract (i : Fin d) : (angular d).X →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ (kernel d)).restrictScalars ℝ).comp (coord i))

theorem phase (x k : Space d) :
    Translation.χ (angular d) (fun j => x j) ((2 * π) • k) =
      Complex.exp (((2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) := by
  have h : (∑ j, (angular d).k ((2 * π) • k) j * x j) = 2 * π * inner ℝ k x := by
    rw [← real_inner_smul_left]
    change (∑ j, ((2 * π) • k) j * x j) = inner ℝ ((2 * π) • k) x
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  unfold Translation.χ
  rw [h,mul_comm]

private theorem cancel (u w v : ℂ) {t : ℂ} (ht : t ≠ 0) :
    (u * (t * v)) * (t⁻¹ * w) = u * (w * v) := by
  calc
    _ = (t * t⁻¹) * (u * (w * v)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht,one_mul]

theorem extract_spec (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (x : Space d) (i : Fin d) :
    extract i (Translation.op (WP d hd) (fun j => x j) ((angular d).higher (d+2) z)) =
      wholeVelocity z x i := by
  let a := fun j => x j
  let y := Translation.op (WP d hd) a ((angular d).higher (d+2) z)
  change (inner ℂ (kernel d) (coord i y)).re = (𝓕⁻ (Cycles.raw z i) x).re
  rw [L2.inner_def,Real.fourierInv_eq']
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [(kernel_mem d).coeFn_toLp, coord_ae i y,
    (Cycles.toAngular d).quasiMeasurePreserving.ae
      (Translation.op_ae (WP d hd) a ((angular d).higher (d+2) z)),
    (Cycles.toAngular d).quasiMeasurePreserving.ae
      (higher_spec (angular d) hz (d+2))] with k hk hc ho hh
  let q := (2 * π) • k
  let b := (angular d).bessel q
  have hn : ((b ^ (d+2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos ((angular d).bessel_pos q) (d+2)).ne'
  change kernel d k = (factor k : ℂ) at hk
  change y.val q = Translation.χ (angular d) a q • ((angular d).higher (d+2) z).val q at ho
  change ((angular d).higher (d+2) z).val q = b ^ (d+2) • z.val q at hh
  have he : Translation.χ (angular d) a q =
      Complex.exp (((2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) := phase x k
  change inner ℂ (kernel d k) (coord i y k) =
    Complex.exp (((2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) •
      ((Real.sqrt (b ^ d))⁻¹ • z.val q) i
  rw [hk,hc,ho,hh,he]
  change inner ℂ ((((b ^ (d + 2))⁻¹ * (Real.sqrt (b ^ d))⁻¹ : ℝ) : ℂ))
    _ = _
  rw [RCLike.inner_apply, Complex.conj_ofReal]
  simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]
  exact cancel _ _ _ hn

end AngularEvaluation

def angularEval (d : ℕ) : (angular d).X →L[ℝ] Euclidean.Space d where
  toFun z := WithLp.toLp 2 fun i => AngularEvaluation.extract i z
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact map_add (AngularEvaluation.extract i) u v
  map_smul' c z := by
    apply PiLp.ext
    intro i
    exact map_smul (AngularEvaluation.extract i) c z
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i => (AngularEvaluation.extract i).continuous)

theorem angularEval_spec (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (x : Euclidean.Space d) :
    angularEval d (Translation.op (WP d hd) (fun j => x j) ((angular d).higher (d+2) z)) =
      wholeVelocity z x := by
  apply PiLp.ext
  exact AngularEvaluation.extract_spec hd hz x

end MMSMPhysical.LocalNative.Deterministic.PW
end
