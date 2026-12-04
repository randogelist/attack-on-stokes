import Spine.Bridges.O5_PeriodicIntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # O5 two-sided periodic weak-gradient calibration

The forward direction tests the original real weakGradient against
real and imaginary character parts times real coordinate vectors.
The converse uses periodicNativeDx_fourier_integral for every native
smooth test, and the actual Hilbert Fourier basis Parseval pairing.

All L² representatives are tracked by a.e. equalities. The periodic
measure remains precisely (periodic d).μ. No abstract derivative
predicate or additional norm equality is assumed.

This is source preparation; the imported candidates and this module
still require the authorized native build and verification.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators ComplexConjugate ContDiff
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

local instance periodicProbabilityWeakGrad (d : ℕ) :
    IsProbabilityMeasure (periodic d).μ := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin d =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
  infer_instance

local instance periodicGradientHolder : ENNReal.HolderTriple 2 2 1 := by
  constructor
  norm_num

private theorem periodicContinuous_memLp (d : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : NativeTorus d → E) (hf : Continuous f) :
    MemLp f 2 (periodic d).μ :=
  ContinuousMap.memLp (p:=2) (μ:=(periodic d).μ) ℝ
    (⟨f,hf⟩ : C(NativeTorus d,E))

private theorem periodicRealComponent_memLp (d : ℕ)
    (u : Field (periodic d)) (i : Fin d) :
    MemLp (fun x => u x i) 2 (periodic d).μ :=
  (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).comp_memLp u

private theorem periodicComplexComponent_memLp (d : ℕ)
    (u : Field (periodic d)) (i : Fin d) :
    MemLp (fun x => (u x i : ℂ)) 2 (periodic d).μ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).comp_memLp u

private theorem periodicComponent_rep (d : ℕ) (u : Field (periodic d)) (i : Fin d) :
    ∀ᵐ x ∂(periodic d).μ, periodicComponent d u i x = (u x i : ℂ) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)).coeFn_compLp u

private theorem periodicComplexTest_integrable (d : ℕ)
    (u : Field (periodic d)) (i : Fin d)
    (φ : NativeTorus d → ℂ) (hφ : Continuous φ) :
    Integrable (fun x => φ x * (u x i : ℂ)) (periodic d).μ :=
  memLp_one_iff_integrable.mp
    ((periodicComplexComponent_memLp d u i).mul' (periodicContinuous_memLp d φ hφ))

/-- The native vector Fourier coefficient, as the actual component
integral with the original negative character. -/
theorem torusFourier_coordinate_integral (d : ℕ) (u : Field (periodic d))
    (i : Fin d) (k : TorusMode d) :
    torusFourier d u k i =
      ∫ x,UnitAddTorus.mFourier (-k) x * (u x i : ℂ) ∂(periodic d).μ := by
  rw [← periodicComponent_coeff]
  unfold periodicScalarCoeff
  apply integral_congr_ae
  filter_upwards [periodicComponent_rep d u i] with x hx
  rw [hx]

private def periodicTestInjection (d : ℕ) (i : Fin d) : ℝ →L[ℝ] Vec d :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)

/-- The original real weakGradient gives every real scalar test
identity, component by component. -/
theorem periodicWeakGradient_scalar_real (d : ℕ) (u : Field (periodic d))
    (g : Fin d → Field (periodic d))
    (h : weakGradient (periodic d) (fun x => u x) (fun j x => g j x))
    (j i : Fin d) (φ : NativeTorus d → ℝ) (hφ : test (periodic d) φ) :
    (∫ x,φ x * g j x i ∂(periodic d).μ) =
      -(∫ x,dx (periodic d) φ j x * u x i ∂(periodic d).μ) := by
  let L := periodicTestInjection d i
  have H := h j (fun x => L (φ x)) (periodicNativeTest_postcomp d φ hφ L)
  simp_rw [periodicNativeDx_postcomp d φ hφ L] at H
  simpa [L,periodicTestInjection,ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right,EuclideanSpace.inner_single_right] using H

/-- Complex scalar tests are justified by real and imaginary native
tests. The products are integrable before taking real/imaginary
parts of the Bochner integrals. -/
theorem periodicWeakGradient_scalar_complex (d : ℕ) (u : Field (periodic d))
    (g : Fin d → Field (periodic d))
    (h : weakGradient (periodic d) (fun x => u x) (fun j x => g j x))
    (j i : Fin d) (φ : NativeTorus d → ℂ) (hφ : test (periodic d) φ) :
    (∫ x,φ x * (g j x i : ℂ) ∂(periodic d).μ) =
      -(∫ x,dx (periodic d) φ j x * (u x i : ℂ) ∂(periodic d).μ) := by
  have hI := periodicComplexTest_integrable d (g j) i φ
    (periodicNativeTest_continuous d φ hφ)
  have hJ := periodicComplexTest_integrable d u i (dx (periodic d) φ j)
    (periodicNativeDx_continuous d φ hφ j)
  have hr := periodicWeakGradient_scalar_real d u g h j i
    (fun x => (φ x).re) (periodicNativeTest_postcomp d φ hφ Complex.reCLM)
  have hi := periodicWeakGradient_scalar_real d u g h j i
    (fun x => (φ x).im) (periodicNativeTest_postcomp d φ hφ Complex.imCLM)
  have hre : dx (periodic d) (fun x => (φ x).re) j =
      fun x => (dx (periodic d) φ j x).re :=
    funext (periodicNativeDx_postcomp d φ hφ Complex.reCLM j)
  have him : dx (periodic d) (fun x => (φ x).im) j =
      fun x => (dx (periodic d) φ j x).im :=
    funext (periodicNativeDx_postcomp d φ hφ Complex.imCLM j)
  rw [hre] at hr
  rw [him] at hi
  apply Complex.ext
  · change Complex.re (∫ x,φ x * (g j x i : ℂ) ∂(periodic d).μ) =
      Complex.re (-(∫ x,dx (periodic d) φ j x * (u x i : ℂ) ∂(periodic d).μ))
    rw [Complex.neg_re,← Complex.reCLM.integral_comp_comm hI,
      ← Complex.reCLM.integral_comp_comm hJ]
    simpa only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero] using hr
  · change Complex.im (∫ x,φ x * (g j x i : ℂ) ∂(periodic d).μ) =
      Complex.im (-(∫ x,dx (periodic d) φ j x * (u x i : ℂ) ∂(periodic d).μ))
    rw [Complex.neg_im,← Complex.imCLM.integral_comp_comm hI,
      ← Complex.imCLM.integral_comp_comm hJ]
    simpa only [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add] using hi

/-- Forward calibration: the original physical weak gradient has
exactly the expected multiplier, at every integer frequency. -/
theorem periodicWeakGradient_fourier (d : ℕ) (u : Field (periodic d))
    (g : Fin d → Field (periodic d))
    (h : weakGradient (periodic d) (fun x => u x) (fun j x => g j x)) :
    ∀ j k,torusFourier d (g j) k =
      derivativeSymbol d j (latticeVector d k) • torusFourier d u k := by
  intro j k
  apply PiLp.ext
  intro i
  let χ : NativeTorus d → ℂ := UnitAddTorus.mFourier (-k)
  let c := derivativeSymbol d j (latticeVector d k)
  change torusFourier d (g j) k i = c * torusFourier d u k i
  rw [torusFourier_coordinate_integral,torusFourier_coordinate_integral]
  change (∫ x,χ x * (g j x i : ℂ) ∂(periodic d).μ) =
    c * (∫ x,χ x * (u x i : ℂ) ∂(periodic d).μ)
  have H := periodicWeakGradient_scalar_complex d u g h j i χ
    (periodicCharacter_native_test d (-k))
  rw [H]
  have he : (fun x => dx (periodic d) χ j x * (u x i : ℂ)) =
      fun x => -c * (χ x * (u x i : ℂ)) := by
    funext x
    change dx (periodic d) (UnitAddTorus.mFourier (-k)) j x * (u x i : ℂ) = _
    rw [periodicCharacter_dx,periodicDerivativeSymbol_neg]
    ring
  rw [he,integral_const_mul,neg_mul,neg_neg]

private theorem periodicCoeff_toLp (d : ℕ) (φ : NativeTorus d → ℂ)
    (hφ : MemLp φ 2 (periodic d).μ) (k : TorusMode d) :
    periodicScalarCoeff d (hφ.toLp φ) k =
      ∫ x,UnitAddTorus.mFourier (-k) x * φ x ∂(periodic d).μ := by
  unfold periodicScalarCoeff
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [hx]

/-- Parseval for one real physical component and one real scalar
test, expressed in the exact scalar Hilbert Fourier basis. -/
private theorem periodicPair_hasSum (d : ℕ) (u : Field (periodic d)) (i : Fin d)
    (f : NativeTorus d → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) 2 (periodic d).μ) :
    HasSum (fun k : TorusMode d =>
      conj (torusFourier d u k i) *
        periodicScalarCoeff d (hf.toLp (fun x => (f x : ℂ))) k)
      ((∫ x,u x i * f x ∂(periodic d).μ : ℝ) : ℂ) := by
  let v := periodicComponent d u i
  let w := hf.toLp (fun x => (f x : ℂ))
  have H := UnitAddTorus.hasSum_prod_mFourierCoeff v w
  have he : (∫ x,conj (v x) * w x ∂(periodic d).μ) =
      ((∫ x,u x i * f x ∂(periodic d).μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [periodicComponent_rep d u i,hf.coeFn_toLp] with x hx hy
    change v x = (u x i : ℂ) at hx
    change w x = (f x : ℂ) at hy
    rw [hx,hy,Complex.conj_ofReal,Complex.ofReal_mul]
  rw [he] at H
  refine H.congr_fun ?_
  intro k
  change conj (periodicScalarCoeff d v k) * periodicScalarCoeff d w k =
    conj (torusFourier d u k i) * periodicScalarCoeff d w k
  rw [periodicComponent_coeff]

private theorem periodicSymbol_conj (d : ℕ) (j : Fin d) (k : TorusMode d) :
    conj (derivativeSymbol d j (latticeVector d k)) =
      -derivativeSymbol d j (latticeVector d k) := by
  simp [derivativeSymbol,Complex.conj_I]
  <;> ring

/-- Converse calibration, using the Fourier derivative identity
for arbitrary native smooth scalar tests and Parseval. -/
theorem periodicWeakGradient_of_fourier (d : ℕ) (u : Field (periodic d))
    (g : Fin d → Field (periodic d))
    (h : ∀ j k,torusFourier d (g j) k =
      derivativeSymbol d j (latticeVector d k) • torusFourier d u k) :
    weakGradient (periodic d) (fun x => u x) (fun j x => g j x) := by
  intro j φ hφ
  let ψ (i : Fin d) (x : NativeTorus d) := φ x i
  let D (i : Fin d) (x : NativeTorus d) := dx (periodic d) φ j x i
  have hψ (i : Fin d) : Continuous (ψ i) :=
    (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).continuous.comp
      (periodicNativeTest_continuous d φ hφ)
  have hD (i : Fin d) : Continuous (D i) :=
    (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).continuous.comp
      (periodicNativeDx_continuous d φ hφ j)
  have hφLp (i : Fin d) : MemLp (fun x => (ψ i x : ℂ)) 2 (periodic d).μ :=
    periodicContinuous_memLp d _ (Complex.continuous_ofReal.comp (hψ i))
  have hDLp (i : Fin d) : MemLp (fun x => (D i x : ℂ)) 2 (periodic d).μ :=
    periodicContinuous_memLp d _ (Complex.continuous_ofReal.comp (hD i))
  have hs (i : Fin d) (k : TorusMode d) :
      periodicScalarCoeff d ((hDLp i).toLp (fun x => (D i x : ℂ))) k =
        derivativeSymbol d j (latticeVector d k) *
          periodicScalarCoeff d ((hφLp i).toLp (fun x => (ψ i x : ℂ))) k := by
    let L : Vec d →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ)
    have ht := periodicNativeTest_postcomp d φ hφ L
    have H := periodicNativeDx_fourier_integral d (fun x => L (φ x)) ht j k
    simp_rw [periodicNativeDx_postcomp d φ hφ L] at H
    rw [periodicCoeff_toLp,periodicCoeff_toLp]
    exact H
  have hpair (i : Fin d) :
      (∫ x,g j x i * ψ i x ∂(periodic d).μ) =
        -(∫ x,u x i * D i x ∂(periodic d).μ) := by
    let f := (hφLp i).toLp (fun x => (ψ i x : ℂ))
    let df := (hDLp i).toLp (fun x => (D i x : ℂ))
    have hg := periodicPair_hasSum d (g j) i (ψ i) (hφLp i)
    have hu := periodicPair_hasSum d u i (D i) (hDLp i)
    have he (k : TorusMode d) :
        conj (torusFourier d (g j) k i) * periodicScalarCoeff d f k =
          -(conj (torusFourier d u k i) * periodicScalarCoeff d df k) := by
      rw [h j k]
      change conj (derivativeSymbol d j (latticeVector d k) * torusFourier d u k i) *
          periodicScalarCoeff d f k =
        -(conj (torusFourier d u k i) * periodicScalarCoeff d df k)
      rw [map_mul,periodicSymbol_conj,show periodicScalarCoeff d df k =
        derivativeSymbol d j (latticeVector d k) * periodicScalarCoeff d f k from hs i k]
      ring
    have hu' := hu.neg.congr_fun (fun k => (he k).symm)
    have H := hg.unique hu'
    have H' := congrArg Complex.re H
    simpa only [Complex.ofReal_re,Complex.neg_re] using H'
  have hgI (i : Fin d) : Integrable (fun x => g j x i * ψ i x) (periodic d).μ :=
    memLp_one_iff_integrable.mp
      ((periodicContinuous_memLp d _ (hψ i)).mul' (periodicRealComponent_memLp d (g j) i))
  have huI (i : Fin d) : Integrable (fun x => u x i * D i x) (periodic d).μ :=
    memLp_one_iff_integrable.mp
      ((periodicContinuous_memLp d _ (hD i)).mul' (periodicRealComponent_memLp d u i))
  change (∫ x,⟪g j x,φ x⟫_ℝ ∂(periodic d).μ) =
    -(∫ x,⟪u x,dx (periodic d) φ j x⟫_ℝ ∂(periodic d).μ)
  calc
    _ = ∫ x,∑ i : Fin d,g j x i * ψ i x ∂(periodic d).μ := by
      simp only [PiLp.inner_apply,Real.inner_apply,ψ]
    _ = -(∫ x,∑ i : Fin d,u x i * D i x ∂(periodic d).μ) := by
      rw [integral_finsetSum _ (fun i _ => hgI i),
        integral_finsetSum _ (fun i _ => huI i),← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hpair i
    _ = _ := by simp only [PiLp.inner_apply,Real.inner_apply,D]

/-- Supply the formerly open native-test calibration itself. -/
theorem periodicWeakGradientCalibration (d : ℕ) :
    PeriodicWeakGradientCalibration d := by
  intro u g
  exact ⟨periodicWeakGradient_fourier d u g,periodicWeakGradient_of_fourier d u g⟩

theorem GGH_PERIODIC_GRADIENT_REALISATION (d : ℕ)
    (u : Field (periodic d)) :
    torusSq d 2 u < ⊤ ↔
      ∃! g : Fin d → Field (periodic d),
        weakGradient (periodic d) (fun x => u x) (fun j x => g j x) :=
  GGH_PERIODIC_GRADIENT_REALISATION_OF_CALIBRATION d
    (periodicWeakGradientCalibration d) u

/-- Transport the exact calibration to the raw representatives of
the original Witness, without changing either velocity or gradient. -/
theorem torusSq_eq_native_weakGradient (d : ℕ)
    (u : Field (periodic d)) (raw : NativeTorus d → Vec d)
    (g : Fin d → NativeTorus d → Vec d)
    (hu : (fun x => u x) =ᵐ[(periodic d).μ] raw)
    (hg : ∀ j,MemLp (g j) 2 (periodic d).μ)
    (hw : weakGradient (periodic d) raw g) :
    torusSq d 2 u = ∑ j,ENNReal.ofReal (‖(hg j).toLp (g j)‖^2) := by
  let G (j : Fin d) : Field (periodic d) := (hg j).toLp (g j)
  have hG : weakGradient (periodic d) (fun x => u x) (fun j x => G j x) := by
    intro j φ hφ
    calc
      _ = ∫ x,⟪g j x,φ x⟫_ℝ ∂(periodic d).μ := by
        apply integral_congr_ae
        filter_upwards [(hg j).coeFn_toLp] with x hx
        change G j x = g j x at hx
        rw [hx]
      _ = -(∫ x,⟪raw x,dx (periodic d) φ j x⟫_ℝ ∂(periodic d).μ) :=
        hw j φ hφ
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
  exact torusSq_eq_gradient_energy d u G (periodicWeakGradient_fourier d u G hG)

theorem torusSq_eq_native_dissipation (d : ℕ)
    {ν : ℝ} {a : Field (periodic d)} (p : LHPath (periodic d) ν a) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      torusSq d 2 (p.1 t) =
        ENNReal.ofReal (dissip (periodic d) p.2.grad t) :=
  witness_dissipation_of_spatial_identity (periodic d) (torusSq d 2)
    (torusSq_eq_native_weakGradient d) p

#check @periodicWeakGradient_fourier
#check @periodicWeakGradient_of_fourier
#check @periodicWeakGradientCalibration
#check @GGH_PERIODIC_GRADIENT_REALISATION
#check @torusSq_eq_native_dissipation

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
