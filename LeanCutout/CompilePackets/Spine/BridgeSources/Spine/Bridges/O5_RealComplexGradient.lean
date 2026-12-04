import Spine.Bridges.O5_GradientRealisation
import Spine.Bridges.O5_WeakGradientCalibration
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # O5 real/complex Euclidean gradient calibration

The native real weak-gradient relation is extended to Schwartz tests
by the preceding test-core theorem. Scalar tests times a coordinate
basis vector give a vector-valued distributional pairing. Taking real
and imaginary parts of the complex scalar Schwartz test then gives
the actual complexified distributional derivative.

Conversely, the inverse-Plancherel reconstruction is identified with
that distributional derivative. Real scalar tests show that its
imaginary part is zero a.e.; hence taking the real part loses no
gradient energy. The real part satisfies the original weakGradient
tests. Uniqueness follows using the actual Fourier multiplier graph.

The definitions below use the original Euclidean measure, original
weakGradient predicate and original wholeSq. This is a source candidate,
not a native compilation or final certification receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter FourierTransform LineDeriv
open scoped ENNReal Topology SchwartzMap FourierTransform InnerProductSpace BigOperators ContDiff

open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

local instance gradientHolder : ENNReal.HolderTriple 2 2 1 := by
  constructor
  norm_num

private abbrev RS (d : ℕ) := 𝓢(Vec d,ℝ)
private abbrev CS (d : ℕ) := 𝓢(Vec d,ℂ)
private abbrev CT (d : ℕ) := 𝓢'(Vec d,CVec d)

private def eDir (d : ℕ) (i : Fin d) : Vec d := EuclideanSpace.single i 1

/-- Linear postcomposition commutes with the genuine Schwartz
directional derivative. -/
theorem gradient_lineDeriv_postcomp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (v : E) (φ : 𝓢(E,F)) :
    ∂_{v} (SchwartzMap.postcompCLM L φ) =
      SchwartzMap.postcompCLM L (∂_{v} φ) := by
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.postcompCLM_apply]
  have H := (L.hasFDerivAt.comp x φ.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun A : E →L[ℝ] G => A v) H

private def basisTest (d : ℕ) (k : Fin d) (φ : RS d) : 𝓢(Vec d,Vec d) :=
  SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (eDir d k)) φ

private theorem basisTest_derivative (d : ℕ) (i k : Fin d) (φ : RS d) :
    vectorTestDerivative d i (basisTest d k φ) =
      basisTest d k (∂_{eDir d i} φ) := by
  change ∂_{eDir d i} (basisTest d k φ) = _
  exact gradient_lineDeriv_postcomp _ _ _

private theorem realPair_basisTest (d : ℕ) (u : Field (euclidean d))
    (k : Fin d) (φ : RS d) :
    ⟪u,(basisTest d k φ).toLp 2 volume⟫_ℝ =
      ∫ x, φ x * u x k := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(basisTest d k φ).coeFn_toLp 2 volume] with x hx
  rw [hx]
  change ⟪u x,φ x • EuclideanSpace.single k (1:ℝ)⟫_ℝ = _
  simp [real_inner_smul_right,EuclideanSpace.inner_single_right]

private theorem gradient_real_test_integrable (d : ℕ)
    (u : Field (euclidean d)) (φ : RS d) :
    Integrable (fun x => φ x • u x) volume :=
  memLp_one_iff_integrable.mp (u.memLp.smul (φ.memLp 2 volume))

private theorem gradient_complex_test_integrable (d : ℕ)
    (u : ComplexEnergy d) (φ : CS d) :
    Integrable (fun x => φ x • u x) volume :=
  memLp_one_iff_integrable.mp (u.memLp.smul (φ.memLp 2 volume))

/-- A scalar real distributional identity, with all vector components
tested at once. -/
def RealScalarGradient (d : ℕ) (u v : Field (euclidean d)) (i : Fin d) : Prop :=
  ∀ φ : RS d, (∫ x,φ x • v x) = -(∫ x,(∂_{eDir d i} φ) x • u x)

theorem realScalarGradient_of_vectorTests
    (d : ℕ) (u v : Field (euclidean d)) (i : Fin d)
    (h : ∀ φ : 𝓢(Vec d,Vec d),
      ⟪v,φ.toLp 2 volume⟫_ℝ =
        -⟪u,(vectorTestDerivative d i φ).toLp 2 volume⟫_ℝ) :
    RealScalarGradient d u v i := by
  intro φ
  apply PiLp.ext
  intro k
  let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj k
  have H := h (basisTest d k φ)
  rw [basisTest_derivative,realPair_basisTest,realPair_basisTest] at H
  change L (∫ x,φ x • v x) = L (-(∫ x,(∂_{eDir d i} φ) x • u x))
  rw [map_neg,← L.integral_comp_comm (gradient_real_test_integrable d v φ),
    ← L.integral_comp_comm (gradient_real_test_integrable d u (∂_{eDir d i} φ))]
  exact H

private def liftScalar (d : ℕ) (φ : RS d) : CS d :=
  SchwartzMap.postcompCLM Complex.ofRealCLM φ

private def realTest (d : ℕ) (φ : CS d) : RS d :=
  SchwartzMap.postcompCLM Complex.reCLM φ

private def imagTest (d : ℕ) (φ : CS d) : RS d :=
  SchwartzMap.postcompCLM Complex.imCLM φ

private theorem liftScalar_derivative (d : ℕ) (i : Fin d) (φ : RS d) :
    ∂_{eDir d i} (liftScalar d φ) = liftScalar d (∂_{eDir d i} φ) :=
  gradient_lineDeriv_postcomp _ _ _

private theorem scalarTest_decompose (d : ℕ) (φ : CS d) :
    φ = liftScalar d (realTest d φ) + Complex.I • liftScalar d (imagTest d φ) := by
  apply SchwartzMap.ext
  intro x
  change φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private def complexDistribution (d : ℕ) (u : Field (euclidean d)) : CT d :=
  ((complexify d).compLp u : ComplexEnergy d)

private theorem complexDistribution_realTest (d : ℕ)
    (u : Field (euclidean d)) (φ : RS d) :
    complexDistribution d u (liftScalar d φ) =
      complexify d (∫ x,φ x • u x) := by
  unfold complexDistribution
  rw [Lp.toTemperedDistribution_apply,
    ← (complexify d).integral_comp_comm (gradient_real_test_integrable d u φ)]
  apply integral_congr_ae
  filter_upwards [(complexify d).coeFn_compLp u] with x hx
  rw [hx,map_smul]
  change (φ x : ℂ) • complexify d (u x) = φ x • complexify d (u x)
  exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _).symm

/-- The actual real-to-complex test adapter. Both real and imaginary
parts of every complex scalar Schwartz test are included. -/
theorem realScalarGradient_to_distribution (d : ℕ)
    (u v : Field (euclidean d)) (i : Fin d)
    (h : RealScalarGradient d u v i) :
    ∂_{eDir d i} (complexDistribution d u) = complexDistribution d v := by
  have hr (φ : RS d) :
      (∂_{eDir d i} (complexDistribution d u)) (liftScalar d φ) =
        complexDistribution d v (liftScalar d φ) := by
    rw [TemperedDistribution.lineDerivOp_apply_apply,liftScalar_derivative,
      map_neg,complexDistribution_realTest,complexDistribution_realTest,
      h φ,map_neg]
  ext1 ψ
  rw [scalarTest_decompose d ψ]
  simp only [map_add,map_smul,hr]

theorem realSchwartzGradientAdapter (d : ℕ) :
    RealSchwartzGradientAdapter d := by
  intro u v i h
  exact realScalarGradient_to_distribution d u v i
    (realScalarGradient_of_vectorTests d u v i h)

theorem wholeSq_eq_native_weakGradient (d : ℕ)
    (u : Field (euclidean d)) (raw : Vec d → Vec d)
    (g : Fin d → Vec d → Vec d)
    (hu : (fun x => u x) =ᵐ[(euclidean d).μ] raw)
    (hg : ∀ i,MemLp (g i) 2 (euclidean d).μ)
    (hw : weakGradient (euclidean d) raw g) :
    wholeSq d 2 u = ∑ i, ENNReal.ofReal (‖(hg i).toLp (g i)‖^2) :=
  wholeSq_eq_native_weakGradient_of_adapter d (realSchwartzGradientAdapter d)
    u raw g hu hg hw

theorem wholeSq_eq_native_dissipation (d : ℕ)
    {ν : ℝ} {a : Field (euclidean d)} (p : LHPath (euclidean d) ν a) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      wholeSq d 2 (p.1 t) =
        ENNReal.ofReal (dissip (euclidean d) p.2.grad t) :=
  wholeSq_eq_native_dissipation_of_adapter d (realSchwartzGradientAdapter d) p

/-- A finite-charge inverse-Plancherel reconstruction is the actual
tempered distributional derivative, in the reverse direction of
the earlier derivative multiplier theorem. -/
theorem wholeDerivativeComplex_distribution (d : ℕ) (i : Fin d)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    ∂_{eDir d i} (complexDistribution d u) =
      (wholeDerivativeComplex d i u : CT d) := by
  let σ := derivativeSymbol d i
  let F := wholeFourier d u
  let W := wholeDerivativeComplex d i u
  let V : ComplexEnergy d := Lp.fourierTransformₗᵢ (Vec d) (CVec d) W
  have hσ : σ.HasTemperateGrowth := by
    unfold σ derivativeSymbol
    fun_prop
  have hmul : (V : CT d) =
      TemperedDistribution.smulLeftCLM (CVec d) σ (F : CT d) := by
    ext1 φ
    rw [Lp.toTemperedDistribution_apply,
      TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [wholeDerivativeComplex_spectral d i u h] with x hx
    change φ x • V x = _
    rw [hx,SchwartzMap.smulLeftCLM_apply_apply hσ,smul_smul,smul_smul,mul_comm]
  have hcoord :
      (fun ξ : Vec d => (⟪ξ,eDir d i⟫_ℝ : ℂ)).HasTemperateGrowth := by
    fun_prop
  have he : σ = (2 * (Real.pi : ℂ) * Complex.I) •
      (fun ξ : Vec d => (⟪ξ,eDir d i⟫_ℝ : ℂ)) := by
    funext ξ
    simp [σ,derivativeSymbol,eDir,EuclideanSpace.inner_single_right,smul_eq_mul]
    <;> ring
  have H : 𝓕 (∂_{eDir d i} (complexDistribution d u)) = 𝓕 (W : CT d) := by
    rw [TemperedDistribution.fourier_lineDerivOp_eq]
    change (2 * (Real.pi : ℂ) * Complex.I) •
      TemperedDistribution.smulLeftCLM (CVec d)
        (fun ξ : Vec d => (⟪ξ,eDir d i⟫_ℝ : ℂ))
        (𝓕 (((complexify d).compLp u : ComplexEnergy d) : CT d)) =
        𝓕 (W : CT d)
    rw [Lp.fourier_toTemperedDistribution_eq,Lp.fourier_toTemperedDistribution_eq,
      ← TemperedDistribution.smulLeftCLM_smul hcoord,← he]
    exact hmul.symm
  have H' := congrArg (fun T : CT d => 𝓕⁻ T) H
  simpa only [fourierInv_fourier_eq] using H'

private def imagifyVelocity (d : ℕ) : CVec d →L[ℝ] Vec d :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin d =>
      Complex.imCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℂ) i)))

private theorem realify_complexify (d : ℕ) (x : Vec d) :
    realifyVelocity d (complexify d x) = x := by
  ext i
  change ((complexify d x) i).re = x i
  rw [complexify_coordinate,Complex.ofReal_re]

private theorem imagify_complexify (d : ℕ) (x : Vec d) :
    imagifyVelocity d (complexify d x) = 0 := by
  ext i
  change ((complexify d x) i).im = 0
  rw [complexify_coordinate,Complex.ofReal_im]

private theorem realify_complexDistribution (d : ℕ) (W : ComplexEnergy d)
    (L : CVec d →L[ℝ] Vec d) (φ : RS d) :
    L ((W : CT d) (liftScalar d φ)) =
      ∫ x,φ x • (L.compLp W) x := by
  rw [Lp.toTemperedDistribution_apply,
    ← L.integral_comp_comm (gradient_complex_test_integrable d W (liftScalar d φ))]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp W] with x hx
  rw [hx]
  change L ((φ x : ℂ) • W x) = φ x • L (W x)
  rw [← RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]

/-- Taking the real part of the reconstructed derivative preserves
the exact real scalar distributional identity. -/
theorem wholeDerivativeReal_scalarGradient (d : ℕ) (i : Fin d)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    RealScalarGradient d u (wholeDerivativeReal d i u) i := by
  intro φ
  let W := wholeDerivativeComplex d i u
  let L := realifyVelocity d
  have H := congrArg (fun T : CT d => T (liftScalar d φ))
    (wholeDerivativeComplex_distribution d i u h)
  rw [TemperedDistribution.lineDerivOp_apply_apply,liftScalar_derivative,
    map_neg,complexDistribution_realTest] at H
  have H' := congrArg L H.symm
  rw [realify_complexDistribution d W L φ,map_neg,realify_complexify] at H'
  exact H'

/-- The reconstructed imaginary part pairs to zero with every real
compact smooth scalar test. Distributional uniqueness makes it zero
in the physical L² space. -/
theorem wholeDerivativeComplex_imag_zero (d : ℕ) (i : Fin d)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    (imagifyVelocity d).compLp (wholeDerivativeComplex d i u) = 0 := by
  let W := wholeDerivativeComplex d i u
  let L := imagifyVelocity d
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((L.compLp W).memLp.locallyIntegrable (by norm_num))
  intro φ hφ hc
  let ψ : RS d := hc.toSchwartzMap hφ
  have H := congrArg (fun T : CT d => T (liftScalar d ψ))
    (wholeDerivativeComplex_distribution d i u h)
  rw [TemperedDistribution.lineDerivOp_apply_apply,liftScalar_derivative,
    map_neg,complexDistribution_realTest] at H
  have H' := congrArg L H.symm
  rw [realify_complexDistribution d W L ψ,map_neg,imagify_complexify,neg_zero] at H'
  exact H'

theorem wholeDerivativeComplex_real (d : ℕ) (i : Fin d)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    (complexify d).compLp (wholeDerivativeReal d i u) =
      wholeDerivativeComplex d i u := by
  let W := wholeDerivativeComplex d i u
  have hz : (fun x => (imagifyVelocity d).compLp W x) =ᵐ[volume] 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mp (wholeDerivativeComplex_imag_zero d i u h)
  apply Lp.ext
  filter_upwards [(complexify d).coeFn_compLp (wholeDerivativeReal d i u),
    (realifyVelocity d).coeFn_compLp W,(imagifyVelocity d).coeFn_compLp W,hz]
    with x hC hR hI h0
  change (complexify d).compLp (wholeDerivativeReal d i u) x = W x
  rw [hC]
  change complexify d ((realifyVelocity d).compLp W x) = W x
  rw [hR]
  apply PiLp.ext
  intro k
  apply Complex.ext
  · rw [complexify_coordinate,Complex.ofReal_re]
    rfl
  · rw [complexify_coordinate,Complex.ofReal_im]
    have hi := congrArg (fun a : Vec d => a k) (hI.symm.trans h0)
    change ((W x) k).im = 0 at hi
    exact hi.symm

/-- No dissipation is lost by taking real parts. -/
theorem wholeDerivativeReal_energy (d : ℕ)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    wholeSq d 2 u = ∑ i : Fin d,ENNReal.ofReal (‖wholeDerivativeReal d i u‖^2) := by
  apply wholeSq_eq_distributional_gradient d u (fun i => wholeDerivativeReal d i u)
  intro i
  rw [wholeDerivativeComplex_real d i u h]
  exact wholeDerivativeComplex_distribution d i u h

/-- Scalar vector distributional identities imply the original
component-contracted real weak-gradient test. -/
theorem weakGradient_of_realScalarGradient (d : ℕ)
    (u : Field (euclidean d)) (g : Fin d → Field (euclidean d))
    (h : ∀ i,RealScalarGradient d u (g i) i) :
    weakGradient (euclidean d) (fun x => u x) (fun i x => g i x) := by
  intro i φ ht
  have H := (euclidean_test_iff d φ).1 ht
  let ψ : 𝓢(Vec d,Vec d) := H.1.toSchwartzMap H.2
  let D := vectorTestDerivative d i ψ
  let ψk (k : Fin d) : RS d :=
    SchwartzMap.postcompCLM (EuclideanSpace.proj k : Vec d →L[ℝ] ℝ) ψ
  have hD (k : Fin d) : ∂_{eDir d i} (ψk k) =
      SchwartzMap.postcompCLM (EuclideanSpace.proj k : Vec d →L[ℝ] ℝ) D :=
    gradient_lineDeriv_postcomp _ _ _
  have hk (k : Fin d) :
      (∫ x,φ x k * g i x k) = -(∫ x,dx (euclidean d) φ i x k * u x k) := by
    let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj k
    have Hk := congrArg L (h i (ψk k))
    rw [map_neg,← L.integral_comp_comm (gradient_real_test_integrable d (g i) (ψk k)),
      ← L.integral_comp_comm (gradient_real_test_integrable d u (∂_{eDir d i} (ψk k))),
      hD k] at Hk
    have hd := vectorTestDerivative_eq_dx d i ψ
    simpa only [L,ψk,SchwartzMap.postcompCLM_apply,ContinuousLinearMap.map_smul,
      EuclideanSpace.coe_proj,smul_eq_mul,D,hd] using Hk
  have hg (k : Fin d) : Integrable (fun x => φ x k * g i x k) volume := by
    exact (EuclideanSpace.proj k : Vec d →L[ℝ] ℝ).integrable_comp
      (gradient_real_test_integrable d (g i) (ψk k))
  have hu (k : Fin d) :
      Integrable (fun x => dx (euclidean d) φ i x k * u x k) volume := by
    have Hk := (EuclideanSpace.proj k : Vec d →L[ℝ] ℝ).integrable_comp
      (gradient_real_test_integrable d u (∂_{eDir d i} (ψk k)))
    rw [hD k] at Hk
    have hd := vectorTestDerivative_eq_dx d i ψ
    simpa only [Function.comp_def,SchwartzMap.postcompCLM_apply,
      ContinuousLinearMap.map_smul,EuclideanSpace.coe_proj,smul_eq_mul,D,hd] using Hk
  change (∫ x,⟪g i x,φ x⟫_ℝ) = -(∫ x,⟪u x,dx (euclidean d) φ i x⟫_ℝ)
  calc
    _ = ∫ x, ∑ k : Fin d,φ x k * g i x k := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp [PiLp.inner_apply,Real.inner_apply,mul_comm]
    _ = -(∫ x, ∑ k : Fin d,dx (euclidean d) φ i x k * u x k) := by
      rw [integral_finsetSum _ (fun k _ => hg k),
        integral_finsetSum _ (fun k _ => hu k),← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => hk k
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem wholeDerivativeReal_weakGradient (d : ℕ)
    (u : Field (euclidean d)) (h : wholeSq d 2 u < ⊤) :
    weakGradient (euclidean d) (fun x => u x)
      (fun i x => wholeDerivativeReal d i u x) :=
  weakGradient_of_realScalarGradient d u (fun i => wholeDerivativeReal d i u)
    (fun i => wholeDerivativeReal_scalarGradient d i u h)

/-- Unique physical real weak gradient, using the same trace and
actual L² classes. No converse norm assumption is needed. -/
theorem GGH_EUCLIDEAN_GRADIENT_REALISATION (d : ℕ)
    (u : Field (euclidean d)) :
    wholeSq d 2 u < ⊤ ↔
      ∃! g : Fin d → Field (euclidean d),
        weakGradient (euclidean d) (fun x => u x) (fun i x => g i x) := by
  have identify (g : Fin d → Field (euclidean d))
      (hg : weakGradient (euclidean d) (fun x => u x) (fun i x => g i x)) :
      wholeSq d 2 u < ⊤ ∧ g = (fun i => wholeDerivativeReal d i u) := by
    have hgLp (i : Fin d) : MemLp (fun x => g i x) 2 (euclidean d).μ := (g i).memLp
    have he (i : Fin d) : (hgLp i).toLp (fun x => g i x) = g i := by
      apply Lp.ext
      exact (hgLp i).coeFn_toLp
    have hE := wholeSq_eq_native_weakGradient d u (fun x => u x)
      (fun i x => g i x) EventuallyEq.rfl hgLp hg
    simp_rw [he] at hE
    have hf : wholeSq d 2 u < ⊤ := by
      rw [hE]
      exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
    refine ⟨hf,?_⟩
    funext i
    have hw := euclidean_weakGradient_schwartz d u (fun x => u x)
      (fun i x => g i x) EventuallyEq.rfl hgLp hg i
    simp_rw [he] at hw
    have hD := realSchwartzGradientAdapter d u (g i) i hw
    have hs := wholeFourier_derivative_ae d i u (g i) hD
    have hv := spectralMultiplierValue_eq volume (derivativeSymbol d i)
      (f:=wholeFourier d u) (g:=wholeFourier d (g i)) hs
    have hC : wholeDerivativeComplex d i u = (complexify d).compLp (g i) := by
      unfold wholeDerivativeComplex
      rw [hv]
      exact (Lp.fourierTransformₗᵢ (Vec d) (CVec d)).symm_apply_apply _
    apply Lp.ext
    have hR := (realifyVelocity d).coeFn_compLp (wholeDerivativeComplex d i u)
    rw [hC] at hR
    filter_upwards [hR,(complexify d).coeFn_compLp (g i)] with x hx hy
    change g i x = wholeDerivativeReal d i u x
    unfold wholeDerivativeReal
    rw [hC,hx,hy,realify_complexify]
  constructor
  · intro h
    exact ⟨(fun i => wholeDerivativeReal d i u),wholeDerivativeReal_weakGradient d u h,
      fun g hg => (identify g hg).2⟩
  · rintro ⟨g,hg,_⟩
    exact (identify g hg).1

#check @realSchwartzGradientAdapter
#check @wholeSq_eq_native_dissipation
#check @wholeDerivativeComplex_distribution
#check @wholeDerivativeComplex_imag_zero
#check @wholeDerivativeReal_energy
#check @GGH_EUCLIDEAN_GRADIENT_REALISATION

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
