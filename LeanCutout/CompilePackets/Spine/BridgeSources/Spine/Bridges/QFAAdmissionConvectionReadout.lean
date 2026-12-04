import Spine.Bridges.QFAAdmissionReality
import Spine.Bridges.O3EuclideanVectorProduct

/-!
# O1/M3: physical Euclidean convection readout

Cross-infer the actual L2 x L2 product theorem from O3, rather than
assuming a Fourier formula for the nonlinear term of a weak solution.
The physical angular contraction is an L2 scalar field, the original
velocity coordinates are L2 scalar fields, and their products are L1.
The classical Fourier integral of each product is the convolution of
the corresponding L2 Plancherel coefficients at every output.

Assemble these identities into the vector negative-convection
coefficient. The resulting signed transfer is exactly the kernel
used in QFAAdmissionEuclideanTriadSwap. The statement concerns
the original physical spatial field, not a new selected trajectory.

This is the spatial product readout. Extension of the time-dependent
weak momentum equation to arbitrary-dimensional band tests, the
low-pass Hilbert energy chain rule and the weighted kinetic defect
calibration are still separate obligations. In particular no
temporal all-high depletion or O1 closure is asserted.

All proof terms, including the imported O3 product and O1 reality
adapters, require matching native validation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionConvectionReadout

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate
open D3_QFB.EnergyPath WeakQFDimensional
open QFAAdmissionGradient QFAAdmissionReality
open QFAAdmissionO1 QFAAdmissionFarUltraviolet
open QFAAdmissionEuclideanTriadSwap QFAAdmissionTransverse

noncomputable section

variable {d : ℕ}

def contract {d : ℕ} (k : Vec d) : CVec d →L[ℂ] ℂ :=
  innerSL ℂ (waveVector k)

/-- Actual scalar angular contraction of the complexified L2 velocity. -/
def contractField (u : Field (euclidean d)) (k : Vec d) : ScalarL2 d :=
  (contract k).compLp ((complexify d).compLp u)

theorem contractField_ae (u : Field (euclidean d)) (k : Vec d) :
    (fun x => contractField u k x) =ᵐ[volume]
      fun x => ⟪waveVector k,complexify d (u x)⟫_ℂ := by
  filter_upwards [(contract k).coeFn_compLp ((complexify d).compLp u),
    (complexify d).coeFn_compLp u] with x hx hc
  change (contract k).compLp ((complexify d).compLp u) x = _
  rw [hx,hc]
  rfl

theorem contractField_fourier_ae (u : Field (euclidean d)) (k : Vec d) :
    (fun j => (𝓕 (contractField u k) : ScalarL2 d) j) =ᵐ[volume]
      fun j => ⟪waveVector k,wholeFourier d u j⟫_ℂ := by
  unfold contractField
  rw [← coordinate_fourier (contract k) ((complexify d).compLp u)]
  exact (contract k).coeFn_compLp (wholeFourier d u)

/-- Complexified real inner products retain the ordinary physical
angular contraction. -/
theorem complexify_inner (v w : Vec d) :
    ⟪complexify d v,complexify d w⟫_ℂ = (⟪v,w⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change (w i : ℂ)*conj (v i : ℂ) = ((inner ℝ (v i) (w i)):ℂ)
  rw [Complex.conj_ofReal,Real.inner_apply,Complex.ofReal_mul,mul_comm]

/-- The actual L1 vector product whose Fourier coefficient gives
the unprojected negative convection at fixed output k. -/
def tensorSlice (u : Field (euclidean d)) (k x : Vec d) : CVec d :=
  ⟪waveVector k,complexify d (u x)⟫_ℂ • complexify d (u x)

theorem tensorSlice_physical (u : Field (euclidean d)) (k x : Vec d) :
    tensorSlice u k x =
      complexify d (⟪(2*Real.pi : ℝ) • k,u x⟫_ℝ • u x) := by
  unfold tensorSlice waveVector
  rw [complexify_inner,map_smul]
  apply PiLp.ext
  intro i
  simp [PiLp.smul_apply,Complex.real_smul]

theorem tensorSlice_integrable (u : Field (euclidean d)) (k : Vec d) :
    Integrable (tensorSlice u k) volume := by
  have hu : MemLp (fun x : Vec d => complexify d (u x)) 2 volume :=
    (Lp.memLp u).continuousLinearMap_comp (complexify d)
  have hc : MemLp (fun x : Vec d =>
      ⟪waveVector k,complexify d (u x)⟫_ℂ) 2 volume :=
    hu.continuousLinearMap_comp (contract k)
  have hm := hc.norm.integrable_mul hu.norm
  apply hm.mono'
    (hc.1.smul hu.1)
  exact .of_forall fun x => by
    rw [tensorSlice,norm_smul]

/-- Classical Fourier integral of an L1 physical tensor, evaluated
at one output frequency. The sign is negative convection. -/
def convForce (u : Field (euclidean d)) (k : Vec d) : CVec d :=
  (-Complex.I) • (𝓕 (tensorSlice u k)) k

def forceTerm (b : CL2 d) (k j : Vec d) : CVec d :=
  (-Complex.I*⟪waveVector k,b j⟫_ℂ) • b (k-j)

private theorem reflected (k : Vec d) :
    MeasurePreserving (fun j : Vec d => k-j) volume volume := by
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure (Vec d)) k).comp
      (Measure.measurePreserving_neg volume)

theorem forceTerm_bound (b : CL2 d) (k j : Vec d) :
    ‖forceTerm b k j‖ ≤ radius k*‖b j‖*‖b (k-j)‖ := by
  unfold forceTerm
  rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have h := norm_inner_le_norm (waveVector k) (b j)
  rw [waveVector_norm] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem forceTerm_integrable (b : CL2 d) (k : Vec d) :
    Integrable (forceTerm b k) volume := by
  have hb := Lp.memLp b
  have hr := hb.comp_measurePreserving (reflected k)
  have hm := (hb.norm.integrable_mul hr.norm).const_mul (radius k)
  have hi : AEStronglyMeasurable (fun j : Vec d =>
      ⟪waveVector k,b j⟫_ℂ) volume :=
    (contract k).continuous.comp_aestronglyMeasurable hb.1
  apply hm.mono'
    ((aestronglyMeasurable_const.mul hi).smul hr.1)
  filter_upwards with j
  simpa only [Function.comp_apply,mul_assoc] using forceTerm_bound b k j

/-- Identify the i-th physical tensor product with the two scalar L2
fields used in the retained O3 convolution theorem. -/
theorem physical_component (u : Field (euclidean d)) (k : Vec d) (i : Fin d) :
    (convForce u k) i =
      (-Complex.I)*(𝓕 (fun x => contractField u k x *
        O3EuclideanVectorProduct.coordinate d u i x)) k := by
  let P := coordinate i
  change P ((-Complex.I) • (𝓕 (tensorSlice u k)) k) = _
  rw [map_smul,smul_eq_mul,Real.fourier_eq,
    ← P.integral_comp_comm
      ((Real.fourierIntegral_convergent_iff k).mpr (tensorSlice_integrable u k)),
    Real.fourier_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [contractField_ae u k,
    O3EuclideanVectorProduct.coordinate_ae d u i] with x hx hi
  rw [hx,hi,map_smul]
  change Real.fourierChar (-inner ℝ x k) •
      P (tensorSlice u k x) =
    Real.fourierChar (-inner ℝ x k) •
      (⟪waveVector k,complexify d (u x)⟫_ℂ*(u x i : ℂ))
  unfold tensorSlice
  rw [map_smul]
  rfl

/-- Exact vector assembly of the O3 L2 product--convolution theorem.
All inner integrals are genuine Bochner integrals. -/
theorem native_convection_convolution (u : Field (euclidean d)) (k : Vec d) :
    convForce u k = ∫ j : Vec d, forceTerm (wholeFourier d u) k j := by
  let b := wholeFourier d u
  apply PiLp.ext
  intro i
  let P := coordinate i
  have h := forceTerm_integrable b k
  change (convForce u k) i = P (∫ j : Vec d, forceTerm b k j)
  rw [← P.integral_comp_comm h,physical_component,
    O3EuclideanProductReadout.product_convolution]
  unfold CriticalConvolution.coefficient
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [contractField_fourier_ae u k,
    (reflected k).quasiMeasurePreserving.ae
      (O3EuclideanVectorProduct.coordinate_fourier_ae d u i)] with j hj hi
  rw [hj,show
    (𝓕 (O3EuclideanVectorProduct.coordinate d u i) :
      ScalarL2 d) (k-j) = wholeFourier d u (k-j) i from hi]
  change (-Complex.I)*
      (⟪waveVector k,b j⟫_ℂ*b (k-j) i) =
    P ((-Complex.I*⟪waveVector k,b j⟫_ℂ) • b (k-j))
  rw [map_smul,coordinate_apply,smul_eq_mul]
  ring

/-- The previous native signed triad kernel is the physical
negative-convection energy pairing, including its sign. -/
theorem transfer_force_pair (b : CL2 d) (k j : Vec d) :
    transfer b (k,j) = 2*(⟪b k,forceTerm b k j⟫_ℂ).re := by
  unfold transfer forceTerm
  rw [inner_smul_right]
  rfl

theorem transfer_row_integrable (b : CL2 d) (k : Vec d) :
    Integrable (fun j : Vec d => transfer b (k,j)) volume := by
  let P : CVec d →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (b k)).restrictScalars ℝ)
  have h := P.integrable_comp (forceTerm_integrable b k)
  have he : (fun j : Vec d => transfer b (k,j)) =
      fun j => 2*P (forceTerm b k j) := by
    funext j
    rw [transfer_force_pair]
    rfl
  rw [he]
  exact h.const_mul 2

/-- The signed row integral is the actual physical Fourier energy
work at that output. This does not yet test the weak evolution
against a time-dependent spectral multiplier. -/
theorem native_transfer_row (u : Field (euclidean d)) (k : Vec d) :
    (∫ j : Vec d, transfer (wholeFourier d u) (k,j)) =
      2*(⟪wholeFourier d u k,convForce u k⟫_ℂ).re := by
  let b := wholeFourier d u
  let P : CVec d →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (b k)).restrictScalars ℝ)
  have he : (fun j : Vec d => transfer b (k,j)) =
      fun j => 2*P (forceTerm b k j) := by
    funext j
    rw [transfer_force_pair]
    rfl
  change (∫ j : Vec d, transfer b (k,j)) = _
  rw [he,integral_const_mul,
    P.integral_comp_comm (forceTerm_integrable b k),
    ← native_convection_convolution u k]
  rfl

#check @tensorSlice_physical
#check @tensorSlice_integrable
#check @native_convection_convolution
#check @transfer_row_integrable
#check @native_transfer_row

end
end AttackOnStokes.Bridges.QFAAdmissionConvectionReadout
