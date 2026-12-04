import Spine.Bridges.QFAAdmissionDimensionalTests
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# O1/M3: L1 tensor / Schwartz Fourier pairing

The nonlinear physical tensor need only be L1. Do NOT apply an L2
Plancherel identity to u_i*u_j. Instead use the ordinary L1 Fourier
integral, the bilinear Fourier interchange, and conjugation of the
inverse Schwartz test. This gives the correct signed pairing of each
tensor component with a spatial derivative of the real inverse test.

The result holds for the actual physical L2 velocity in any finite
dimension, without H1 or spectral support assumptions on that velocity.
It is the scalar spatial portion of the annular momentum readout.
Assembling the vector time identity, band density, the band-valued
Bochner RHS and temporal depletion are separate obligations.

No native compiler or final certification receipt is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.QFAAdmissionSpectralPairing

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap LineDeriv ComplexConjugate
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient QFAAdmissionReality QFAAdmissionConvectionReadout
open QFAAdmissionPlanarWork

noncomputable section

variable {d : ℕ}

abbrev ScalarTest (d : ℕ) := 𝓢(Vec d,ℂ)

/-- Conjugating the inverse transform changes the sign of the Fourier
phase and conjugates the spectral test. -/
theorem conjugate_inverse (g : ScalarTest d) (x : Vec d) :
    conj ((𝓕⁻ g : ScalarTest d) x) =
      𝓕 (fun k : Vec d => conj (g k)) x := by
  change conj (𝓕⁻ (g : Vec d → ℂ) x) = _
  rw [Real.fourierInv_eq',← integral_conj,Real.fourier_eq']
  apply integral_congr
  intro k
  simp only [smul_eq_mul,map_mul,Complex.conj_exp,Complex.conj_ofReal,Complex.conj_I]
  congr 2
  push_cast
  ring

/-- The genuine L1 x Schwartz pairing, with the classical Fourier
integral on the L1 side. No L2 membership of the product is used. -/
theorem L1_inverse_pair (H : Vec d → ℂ) (hH : Integrable H volume)
    (g : ScalarTest d) :
    (∫ x : Vec d, H x*conj ((𝓕⁻ g : ScalarTest d) x)) =
      ∫ k : Vec d, (𝓕 H) k*conj (g k) := by
  have hg : Integrable (fun k : Vec d => conj (g k)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp g.integrable
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L:=innerₗ (Vec d))
    Real.continuous_fourierChar continuous_inner hH hg
  calc
    _ = ∫ x : Vec d, H x*𝓕 (fun k : Vec d => conj (g k)) x := by
      apply integral_congr
      intro x
      rw [conjugate_inverse]
    _ = _ := by
      simpa only [Real.fourier_eq,ContinuousLinearMap.mul_apply',
        LinearMap.flip_apply,real_inner_comm] using h.symm

private theorem inverse_pair_integrable (H : Vec d → ℂ)
    (hH : Integrable H volume) (g : ScalarTest d) :
    Integrable (fun x : Vec d => H x*conj ((𝓕⁻ g : ScalarTest d) x)) volume := by
  let q : ScalarTest d := 𝓕⁻ g
  let C := SchwartzMap.seminorm ℝ 0 0 q
  apply (hH.norm.mul_const C).mono'
    (hH.aestronglyMeasurable.mul
      (Complex.conjCLE.continuous.comp q.continuous).aestronglyMeasurable)
  exact .of_forall fun x => by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ q x) (norm_nonneg _)

/-- The real physical test is the real part of an inverse complex
Schwartz spectrum. Hermitian symmetry of the test is unnecessary. -/
theorem real_L1_inverse_pair (H : Vec d → ℝ) (hH : Integrable H volume)
    (g : ScalarTest d) :
    (∫ x : Vec d, H x*((𝓕⁻ g : ScalarTest d) x).re) =
      (∫ k : Vec d, (𝓕 (fun x => (H x : ℂ))) k*conj (g k)).re := by
  let C : Vec d → ℂ := fun x => (H x : ℂ)
  have hc : Integrable C volume := Complex.ofRealCLM.integrable_comp hH
  rw [← L1_inverse_pair C hc g]
  change _ = Complex.reCLM (∫ x : Vec d, C x*conj ((𝓕⁻ g : ScalarTest d) x))
  rw [← Complex.reCLM.integral_comp_comm (inverse_pair_integrable C hc g)]
  apply integral_congr
  intro x
  change H x*((𝓕⁻ g : ScalarTest d) x).re =
    ((H x:ℂ)*conj ((𝓕⁻ g : ScalarTest d) x)).re
  simp [Complex.mul_re]

/-- A spatial tensor component of the original physical L2 velocity. -/
def tensor (u : Field (euclidean d)) (i j : Fin d) (x : Vec d) : ℝ :=
  u x i*u x j

theorem tensor_integrable (u : Field (euclidean d)) (i j : Fin d) :
    Integrable (tensor u i j) volume := by
  have hi : MemLp (fun x : Vec d => u x i) 2 volume :=
    (Lp.memLp u).continuousLinearMap_comp
      (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin d => ℝ) i)
  have hj : MemLp (fun x : Vec d => u x j) 2 volume :=
    (Lp.memLp u).continuousLinearMap_comp
      (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin d => ℝ) j)
  exact hi.integrable_mul hj

def tensorFourier (u : Field (euclidean d)) (i j : Fin d) : Vec d → ℂ :=
  𝓕 (fun x => (tensor u i j x:ℂ))

def angular (i : Fin d) (k : Vec d) : ℝ := 2*Real.pi*k i

/-- Actual spectral derivative multiplier in the normalization of
wholeFourier. -/
def derivativeSpectrum (i : Fin d) (g : ScalarTest d) : ScalarTest d :=
  𝓕 (dTest i (𝓕⁻ g : ScalarTest d))

theorem derivativeSpectrum_apply (i : Fin d) (g : ScalarTest d) (k : Vec d) :
    derivativeSpectrum i g k = Complex.I*(angular i k:ℂ)*g k := by
  unfold derivativeSpectrum
  change (𝓕 (∂_{EuclideanSpace.single i 1} (𝓕⁻ g : ScalarTest d))) k = _
  rw [SchwartzMap.fourier_lineDerivOp_eq,fourier_fourierInv_eq]
  have hm : (fun x : Vec d => inner ℝ x (EuclideanSpace.single i 1)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (EuclideanSpace.single i 1)).hasTemperateGrowth
  rw [SchwartzMap.smul_apply,SchwartzMap.smulLeftCLM_apply_apply hm]
  simp only [EuclideanSpace.inner_single_right,Complex.real_smul,smul_eq_mul,angular,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

/-- The sign in the negative-convection readout comes from conjugating
the spectral derivative of the test, not from an assumed skew energy
identity for the full weak field. -/
theorem scalar_convection_pair (u : Field (euclidean d))
    (i j : Fin d) (g : ScalarTest d) :
    (∫ x : Vec d, tensor u i j x*
      (dTest i (𝓕⁻ g : ScalarTest d) x).re) =
    (∫ k : Vec d, ((-Complex.I)*(angular i k:ℂ))*tensorFourier u i j k*
      conj (g k)).re := by
  have h := real_L1_inverse_pair (tensor u i j) (tensor_integrable u i j)
    (derivativeSpectrum i g)
  have he : (𝓕⁻ (derivativeSpectrum i g) : ScalarTest d) =
      dTest i (𝓕⁻ g : ScalarTest d) := by
    unfold derivativeSpectrum
    rw [fourierInv_fourier_eq]
  rw [he] at h
  rw [h]
  congr 1
  apply integral_congr
  intro k
  change tensorFourier u i j k*conj (derivativeSpectrum i g k) = _
  rw [derivativeSpectrum_apply]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

/-- If a literal real vector Schwartz test is reconstructed as the
real inverse transform of its scalar spectral coordinates, its
coordinate spatial derivative has the exact inverse-test readout. -/
theorem real_test_derivative (v : QFAAdmissionDimensionalTests.Test d)
    (g : Fin d → ScalarTest d)
    (hv : ∀ x j,v x j=((𝓕⁻ (g j) : ScalarTest d) x).re)
    (i j : Fin d) (x : Vec d) :
    dx (euclidean d) v i x j =
      (dTest i (𝓕⁻ (g j) : ScalarTest d) x).re := by
  let P : Vec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) j
  have h : v.postcompCLM P = (𝓕⁻ (g j) : ScalarTest d).postcompCLM Complex.reCLM := by
    apply SchwartzMap.ext
    intro y
    exact hv y j
  have eq := congrArg (fun q : 𝓢(Vec d,ℝ) => q x)
    (dTest_postcomp P v i)
  have eq' := congrArg (fun q : 𝓢(Vec d,ℝ) => q x)
    (dTest_postcomp Complex.reCLM (𝓕⁻ (g j) : ScalarTest d) i)
  rw [dx_dTest]
  change P (dTest i v x)=Complex.reCLM (dTest i (𝓕⁻ (g j) : ScalarTest d) x)
  change P (dTest i v x)=dTest i (v.postcompCLM P) x at eq
  change Complex.reCLM (dTest i (𝓕⁻ (g j) : ScalarTest d) x)=
    dTest i ((𝓕⁻ (g j) : ScalarTest d).postcompCLM Complex.reCLM) x at eq'
  rw [eq,h,← eq']

/-- Exact physical tensor-coordinate work against the original
annular inverse test, now stated with the native spatial derivative. -/
theorem native_tensor_pair (u : Field (euclidean d))
    (v : QFAAdmissionDimensionalTests.Test d)
    (g : Fin d → ScalarTest d)
    (hv : ∀ x j,v x j=((𝓕⁻ (g j) : ScalarTest d) x).re)
    (i j : Fin d) :
    (∫ x : Vec d, u x i*u x j*dx (euclidean d) v i x j) =
    (∫ k : Vec d, ((-Complex.I)*(angular i k:ℂ))*tensorFourier u i j k*
      conj (g j k)).re := by
  simp_rw [real_test_derivative v g hv i j]
  exact scalar_convection_pair u i j (g j)

#check @L1_inverse_pair
#check @real_L1_inverse_pair
#check @scalar_convection_pair
#check @native_tensor_pair

end
end AttackOnStokes.Bridges.QFAAdmissionSpectralPairing
