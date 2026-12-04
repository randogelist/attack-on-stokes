import Spine.Bridges.QFAAdmissionSpectralPairing

/-!
# O1/M3: vector momentum pairing on literal annular tests

Use the O3 scalar coordinate Plancherel readout, the O1 physical L1
tensor pairing, and the original weak gradient Fourier identity.
All scalar products are genuinely integrable. The gradient is read
from the actual native witness and is not obtained by differentiating
a chosen time representative.

The finite component sum of the signed momentum work is recorded
explicitly. This is the coordinate form of the vector pairing with
the negative convection and viscosity. The finite angular tensor
contraction is also identified with the existing convForce.

The band-valued Bochner RHS and its dense test closure still have
to be supplied; this file does not assert the weighted cap balance
or the missing temporal depletion. All declarations are uncompiled
proof-source candidates, not a work or final-certification receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionVectorMomentum

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap LineDeriv ComplexConjugate
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient QFAAdmissionReality QFAAdmissionSpectralPairing
open QFAAdmissionConvectionReadout
open QFAAdmissionPlanarWork

noncomputable section

variable {d : ℕ}

abbrev Test (d : ℕ) := QFAAdmissionDimensionalTests.Test d

/-- Scalar Plancherel with the actual physical real coordinate.
The real part is taken only after pairing, so the spectral test does
not need to satisfy a Hermitian constraint. -/
theorem coordinate_inverse_pair (u : Field (euclidean d))
    (j : Fin d) (g : ScalarTest d) :
    (∫ x : Vec d, u x j*((𝓕⁻ g : ScalarTest d) x).re) =
      (∫ k : Vec d, wholeFourier d u k j*conj (g k)).re := by
  let f := O3EuclideanVectorProduct.coordinate d u j
  let q : ScalarTest d := 𝓕⁻ g
  let h := q.toLp 2 (volume : Measure (Vec d))
  have hFour : (𝓕 h : ScalarL2 d) = g.toLp 2 volume := by
    change 𝓕 (q.toLp 2) = g.toLp 2
    rw [SchwartzMap.toLp_fourier_eq]
    change (𝓕 (𝓕⁻ g : ScalarTest d)).toLp 2 = _
    rw [fourier_fourierInv_eq]
  have hP := Lp.inner_fourier_eq h f
  rw [hFour] at hP
  have hp : (∫ x : Vec d, u x j*(q x).re) = (⟪h,f⟫_ℂ).re := by
    rw [L2.inner_def]
    change _ = Complex.reCLM (∫ x : Vec d, ⟪h x,f x⟫_ℂ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner h f)]
    apply integral_congr_ae
    filter_upwards [q.coeFn_toLp 2 volume,
      O3EuclideanVectorProduct.coordinate_ae d u j] with x hx hf
    change u x j*(q x).re = (⟪h x,f x⟫_ℂ).re
    rw [show h x=q x from hx,show f x=(u x j:ℂ) from hf]
    change _ = ((u x j:ℂ)*conj (q x)).re
    simp [Complex.mul_re]
  have hS : (⟪g.toLp 2 (volume : Measure (Vec d)),(𝓕 f : ScalarL2 d)⟫_ℂ).re =
      (∫ k : Vec d,wholeFourier d u k j*conj (g k)).re := by
    rw [L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume,
      O3EuclideanVectorProduct.coordinate_fourier_ae d u j] with k hk hf
    rw [hk,show (𝓕 f : ScalarL2 d) k = wholeFourier d u k j from hf]
    rfl
  change (∫ x : Vec d,u x j*(q x).re) = _
  rw [hp,← hP,hS]

/-- Every angular tensor component is paid by the native L1 product. -/
theorem complexTensor_integrable (u : Field (euclidean d)) (i j : Fin d) :
    Integrable (fun x : Vec d => (tensor u i j x:ℂ)) volume :=
  Complex.ofRealCLM.integrable_comp (tensor_integrable u i j)

theorem tensorFourier_norm_le (u : Field (euclidean d)) (i j : Fin d) (k : Vec d) :
    ‖tensorFourier u i j k‖ ≤ ∫ x : Vec d, ‖(tensor u i j x:ℂ)‖ := by
  unfold tensorFourier
  rw [Real.fourier_eq]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Circle.norm_smul])

theorem tensorFourier_continuous (u : Field (euclidean d)) (i j : Fin d) :
    Continuous (tensorFourier u i j) := by
  let f : Vec d → ℂ := fun x => (tensor u i j x:ℂ)
  have hf := memLp_one_iff_integrable.mpr (complexTensor_integrable u i j)
  have h := (Lp.fourierTransform (hf.toLp f)).continuous
  simpa only [tensorFourier,f,Real.fourierTransform_toLp] using h

/-- The angular contraction in the already constructed physical force
is exactly the finite sum of scalar tensor Fourier coefficients. -/
theorem force_component_sum (u : Field (euclidean d)) (k : Vec d) (j : Fin d) :
    convForce u k j =
      ∑ i : Fin d, ((-Complex.I)*(angular i k:ℂ))*tensorFourier u i j k := by
  have hphys : (fun x : Vec d => contractField u k x*
      O3EuclideanVectorProduct.coordinate d u j x) =ᵐ[volume]
      (fun x => ∑ i : Fin d,(angular i k:ℂ)*(tensor u i j x:ℂ)) := by
    filter_upwards [contractField_ae u k,
      O3EuclideanVectorProduct.coordinate_ae d u j] with x hx hy
    rw [hx,hy]
    unfold waveVector
    rw [complexify_inner,PiLp.inner_apply]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply,PiLp.smul_apply,smul_eq_mul,angular,tensor,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [physical_component,Real.fourier_congr_ae hphys k,Real.fourier_eq]
  have hphase (i : Fin d) :
      Integrable (fun x : Vec d => Real.fourierChar (-inner ℝ x k) •
        (tensor u i j x:ℂ)) volume :=
    (Real.fourierIntegral_convergent_iff k).mpr (complexTensor_integrable u i j)
  have hsplit : (fun x : Vec d => Real.fourierChar (-inner ℝ x k) •
      (∑ i : Fin d,(angular i k:ℂ)*(tensor u i j x:ℂ))) =
      fun x => ∑ i : Fin d,(angular i k:ℂ)*
        (Real.fourierChar (-inner ℝ x k) • (tensor u i j x:ℂ)) := by
    funext x
    simp only [Circle.smul_def,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit,integral_finsetSum Finset.univ
    (fun i _ => (hphase i).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  change (-Complex.I)*((angular i k:ℂ)*tensorFourier u i j k)=_
  ring

/-- Actual spectral tensor pair integrability, including the derivative
factor. Use the Schwartz derivative spectrum, not a higher norm of u. -/
theorem tensor_pair_integrable (u : Field (euclidean d))
    (i j : Fin d) (g : ScalarTest d) :
    Integrable (fun k : Vec d => ((-Complex.I)*(angular i k:ℂ))*
      tensorFourier u i j k*conj (g k)) volume := by
  let C := ∫ x : Vec d,‖(tensor u i j x:ℂ)‖
  let q := derivativeSpectrum i g
  have eq (k : Vec d) : ((-Complex.I)*(angular i k:ℂ))*
      tensorFourier u i j k*conj (g k) = tensorFourier u i j k*conj (q k) := by
    dsimp [q]
    rw [derivativeSpectrum_apply]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  simp_rw [eq]
  apply (q.integrable.norm.const_mul C).mono'
    ((tensorFourier_continuous u i j).aestronglyMeasurable.mul
      (Complex.conjCLE.continuous.comp q.continuous).aestronglyMeasurable)
  exact .of_forall fun k => by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (tensorFourier_norm_le u i j k) (norm_nonneg _)

/-- The literal component form of the weak-gradient Fourier readout.
The physical weak gradient, not a second derivative of the weak
velocity, is paired against the derivative of the test. -/
theorem gradient_coordinate_pair
    (u : Field (euclidean d)) (raw : Vec d → Vec d)
    (grad : Fin d → Vec d → Vec d) (G : Fin d → Field (euclidean d))
    (hu : (fun x => u x) =ᵐ[volume] raw)
    (hG : ∀ i,(fun x => G i x) =ᵐ[volume] grad i)
    (hw : weakGradient (euclidean d) raw grad)
    (v : Test d) (g : Fin d → ScalarTest d)
    (hv : ∀ x j,v x j=((𝓕⁻ (g j) : ScalarTest d) x).re)
    (i j : Fin d) :
    (∫ x : Vec d,grad i x j*dx (euclidean d) v i x j) =
      (∫ k : Vec d,((angular i k)^2:ℝ) •
        (wholeFourier d u k j*conj (g j k))).re := by
  have hp : (∫ x : Vec d,grad i x j*dx (euclidean d) v i x j) =
      ∫ x : Vec d,G i x j*((𝓕⁻ (derivativeSpectrum i (g j)) : ScalarTest d) x).re := by
    have e : (𝓕⁻ (derivativeSpectrum i (g j)) : ScalarTest d) =
        dTest i (𝓕⁻ (g j) : ScalarTest d) := by
      unfold derivativeSpectrum
      rw [fourierInv_fourier_eq]
    rw [e]
    apply integral_congr_ae
    filter_upwards [hG i] with x hx
    rw [hx,real_test_derivative v g hv i j]
  rw [hp,coordinate_inverse_pair]
  congr 1
  apply integral_congr_ae
  filter_upwards [weakGradient_fourier_ae u raw grad G hu hG hw] with k hk
  rw [hk i,derivativeSpectrum_apply]
  simp only [EuclideanSpace.inner_single_right,PiLp.smul_apply,smul_eq_mul,
    angular,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.real_smul,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring_nf
  simp [Complex.I_sq]

/-- A real coordinate derivative is genuinely bounded; this proves
L1 integrability of each physical nonlinear component. -/
theorem physical_tensor_pair_integrable (u : Field (euclidean d))
    (v : Test d) (i j : Fin d) :
    Integrable (fun x : Vec d => u x i*u x j*dx (euclidean d) v i x j) volume := by
  let q := dTest i v
  let C := SchwartzMap.seminorm ℝ 0 0 q
  have hq : Continuous (fun x : Vec d => q x j) :=
    (PiLp.continuous_apply 2 _ j).comp q.continuous
  simp_rw [dx_dTest]
  change Integrable (fun x => tensor u i j x*q x j) volume
  apply ((tensor_integrable u i j).norm.mul_const C).mono'
    ((tensor_integrable u i j).aestronglyMeasurable.mul hq.aestronglyMeasurable)
  exact .of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((PiLp.norm_apply_le (q x) j).trans (SchwartzMap.norm_le_seminorm ℝ q x))
      (norm_nonneg _)

/-- Coordinate form of the full nonlinear vector pairing; the finite
sum is assembled only after establishing every spatial integrability
statement. -/
theorem convection_vector_pair (u : Field (euclidean d))
    (v : Test d) (g : Fin d → ScalarTest d)
    (hv : ∀ x j,v x j=((𝓕⁻ (g j) : ScalarTest d) x).re) :
    (∫ x : Vec d,∑ i : Fin d,u x i*⟪u x,dx (euclidean d) v i x⟫_ℝ) =
      ∑ j : Fin d,(∫ k : Vec d,convForce u k j*conj (g j k)).re := by
  have eq (x : Vec d) :
      (∑ i : Fin d,u x i*⟪u x,dx (euclidean d) v i x⟫_ℝ) =
        ∑ i : Fin d,∑ j : Fin d,u x i*u x j*dx (euclidean d) v i x j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [PiLp.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.inner_apply]
    ring
  simp_rw [eq]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
    (fun j _ => physical_tensor_pair_integrable u v i j))]
  have hs (i : Fin d) : (∫ x : Vec d,∑ j : Fin d,
      u x i*u x j*dx (euclidean d) v i x j) =
        ∑ j : Fin d,∫ x : Vec d,u x i*u x j*dx (euclidean d) v i x j :=
    integral_finsetSum Finset.univ (fun j _ => physical_tensor_pair_integrable u v i j)
  simp_rw [hs,native_tensor_pair u v g hv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [force_component_sum,Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => tensor_pair_integrable u i j (g j)),
    Complex.re_sum]

/-- Componentwise physical trace and gradient pairing of the same
fixed test. These are precisely the two linear readouts needed by
the Hilbert primitive. -/
theorem trace_vector_pair (u : Field (euclidean d))
    (v : Test d) (g : Fin d → ScalarTest d)
    (hv : ∀ x j,v x j=((𝓕⁻ (g j) : ScalarTest d) x).re) :
    (∫ x : Vec d,⟪u x,v x⟫_ℝ) =
      ∑ j : Fin d,(∫ k : Vec d,wholeFourier d u k j*conj (g j k)).re := by
  have hi (j : Fin d) : Integrable (fun x : Vec d => u x j*v x j) volume :=
    ((Lp.memLp u).continuousLinearMap_comp (PiLp.proj 2 (𝕜:=ℝ)
      (fun _ : Fin d => ℝ) j)).integrable_mul
      ((v.memLp 2 volume).continuousLinearMap_comp (PiLp.proj 2 (𝕜:=ℝ)
        (fun _ : Fin d => ℝ) j))
  have he (x : Vec d) : ⟪u x,v x⟫_ℝ=∑ j : Fin d,u x j*v x j := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.inner_apply,mul_comm]
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [hv _ j]
  exact coordinate_inverse_pair u j (g j)

#check @coordinate_inverse_pair
#check @force_component_sum
#check @tensor_pair_integrable
#check @gradient_coordinate_pair
#check @convection_vector_pair
#check @trace_vector_pair

end
end AttackOnStokes.Bridges.QFAAdmissionVectorMomentum
