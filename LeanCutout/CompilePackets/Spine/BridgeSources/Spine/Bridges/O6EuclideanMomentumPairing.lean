import Spine.Bridges.O6EuclideanSpatialWitness
import Spine.Bridges.QFAAdmissionVectorMomentum
import Spine.Bridges.EuclideanBessel

/-!
# O6: literal Euclidean signed convection and Schwartz graph dual

The O1 L1 physical tensor Fourier integral is the same nonlinear
force as the native projected Hilbert graph. Move the bounded Leray
projection through the genuine convolution integral. It disappears
when paired with a transverse test spectrum.

For every real order r, the graph dual of a Schwartz spectrum is
the test multiplied by m^(-r/2). The existing Bessel symbol growth
theorem gives a Schwartz function, hence a bounded L² pairing even
at r=-1 (the lower coordinate in dimension two).

The readout is identified with the ordinary physical L² pairing
whenever the graph coordinate matches a physical velocity. These
identities will be used in the time primitive; the full viscous and
spacetime momentum assembly is not asserted here. No probability
tightness, native compilation or final certification is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6EuclideanMomentumPairing

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology InnerProductSpace FourierTransform SchwartzMap ComplexConjugate BigOperators LineDeriv
open WeakQFDimensional O6EuclideanEnergyReadout
open QFAAdmissionGradient (CVec CL2)
open QFAAdmissionConvectionReadout (convForce forceTerm forceTerm_integrable native_convection_convolution)
open QFAAdmissionFarUltraviolet (waveVector)
open QFAAdmissionVectorMomentum (trace_vector_pair convection_vector_pair)
noncomputable section

variable (q : ℕ)
local notation "d" => (q+2)
local notation "X" => FourierTrace.Euclidean d
local notation "G" => FourierTrace.euclidean d
local notation "E" => D3_QFB.EnergyPath.Field (D3_QFB.EnergyPath.euclidean d)
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Euclidean.convection q

abbrev Test := 𝓢(X,X)
abbrev Spectrum := 𝓢(X,CVec d)

/-- The physical angular vector of O1 and the native tensor chart
are exactly the same vector, including the zero frequency. -/
theorem wave_eq (ξ : X) : SpatialFlux.Euclidean.k q ξ=waveVector ξ := by
  apply PiLp.ext
  intro i
  simp [FluxEnergy.wave,waveVector,PiLp.smul_apply,Complex.real_smul]

/-- The actual signed native force is the Leray projection of the
classical L¹ tensor Fourier transform of the same physical slice.
This requires no global L¹ assumption on the velocity itself. -/
theorem signed_convection_read (v : E) (b : H G)
    (matchMid : Matches q (s+1/2) b v) :
    coefficients G (s-1) (-(B b b)) =ᵐ[volume]
      fun ξ => ProjectedTensor.project (waveVector ξ) (convForce v ξ) := by
  let f := wholeFourier d v
  let raw := SpatialFlux.Euclidean.raw q b
  have hraw : raw=ᵐ[volume] (fun ξ => f ξ) := by
    change coefficients G (SpatialFlux.alpha q) b=ᵐ[volume] _
    rw [show SpatialFlux.alpha q=s+1/2 by unfold SpatialFlux.alpha; ring]
    exact matchMid.symm
  have hB := SpatialFlux.Euclidean.coefficients_B q b b
  have hneg : coefficients G (s-1) (-(B b b))=ᵐ[volume]
      fun ξ => -coefficients G (s-1) (B b b) ξ := by
    simpa only [neg_one_smul,Pi.smul_apply] using
      FluxNorm.raw_smul G (s-1) (-1) (B b b)
  filter_upwards [hneg,hB] with ξ hn hb
  rw [hn,convection_diagonal q]
  change -coefficients G (SpatialFlux.target q) (SpatialFlux.Euclidean.B q b b) ξ=_
  rw [hb]
  change -ProjectedTensor.integral volume (SpatialFlux.Euclidean.k q) raw raw ξ=_
  rw [FluxAlgebra.congr_ae volume (SpatialFlux.Euclidean.k q) hraw hraw]
  rw [native_convection_convolution]
  let P := ProjectedTensor.project (waveVector ξ)
  rw [← P.integral_comp_comm (forceTerm_integrable f ξ)]
  unfold ProjectedTensor.integral
  rw [← integral_neg]
  apply integral_congr
  intro z
  rw [wave_eq q ξ]
  change -P ((Complex.I*⟪waveVector ξ,f z⟫_ℂ) • f (ξ-z)) =
    P (forceTerm f ξ z)
  rw [← map_neg]
  congr 1
  unfold forceTerm
  rw [neg_mul,neg_smul]

/-- The orthogonal projection can be removed from a pairing with a
transverse test. The complex inner-product convention is fixed here
before taking real parts. -/
theorem project_pair (k a g : CVec d) (hg : ⟪k,g⟫_ℂ=0) :
    ⟪g,ProjectedTensor.project k a⟫_ℂ=⟪g,a⟫_ℂ := by
  have h : ⟪g,k⟫_ℂ=0 := by
    rw [← inner_conj_symm, hg,map_zero]
  rw [ProjectedTensor.project_formula,inner_sub_right,inner_smul_right,h,mul_zero,sub_zero]

/-- All-real-order bounded dual test. Negative orders are allowed
because multiplication of a Schwartz function by the Bessel symbol
is an operation in Schwartz space, not an unbounded L² operator. -/
def weightedSpectrum (r : ℝ) (g : Spectrum q) : Spectrum q :=
  SchwartzMap.smulLeftCLM (CVec d) (EuclideanSobolev.symbol (-r)) g

theorem weightedSpectrum_apply (r : ℝ) (g : Spectrum q) (ξ : X) :
    weightedSpectrum q r g ξ=G.m ξ^(-r/2) • g ξ := by
  unfold weightedSpectrum
  rw [SchwartzMap.smulLeftCLM_apply_apply (EuclideanSobolev.symbol_growth (-r))]
  change ((G.m ξ^(-r/2):ℝ):ℂ) • g ξ=_
  exact Complex.coe_smul _ _

def dualLp (r : ℝ) (g : Spectrum q) : CL2 d :=
  (weightedSpectrum q r g).toLp 2 volume

theorem dualLp_ae (r : ℝ) (g : Spectrum q) :
    (fun ξ => dualLp q r g ξ)=ᵐ[volume] fun ξ => G.m ξ^(-r/2) • g ξ :=
  ((weightedSpectrum q r g).coeFn_toLp 2 volume).trans
    (.of_forall fun ξ => weightedSpectrum_apply q r g ξ)

/-- Bounded real linear functional on the native graph coordinate.
Its domain is the actual solenoidal Hilbert carrier. -/
def pair (r : ℝ) (g : Spectrum q) : H G →L[ℝ] ℝ :=
  (Complex.reCLM.comp ((innerSL ℂ (dualLp q r g)).restrictScalars ℝ)).comp
    (FourierTrace.solenoidal G).subtypeL

theorem pair_integral (r : ℝ) (g : Spectrum q) (x : H G) :
    pair q r g x=(∫ ξ : X,⟪g ξ,coefficients G r x ξ⟫_ℂ).re := by
  change (⟪dualLp q r g,x.val⟫_ℂ).re=_
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [dualLp_ae q r g] with ξ h
  rw [h,coefficients,inner_smul_ofReal_left,inner_smul_ofReal_right]

theorem component_integrable (r : ℝ) (g : Spectrum q) (x : H G) (j : Fin d) :
    Integrable (fun ξ : X => coefficients G r x ξ j * conj (g ξ j)) volume := by
  let P : CVec d →L[ℂ] ℂ := QFAAdmissionReality.coordinate j
  have h₁ : MemLp (fun ξ : X => x.val ξ j) 2 volume :=
    (Lp.memLp x.val).continuousLinearMap_comp P
  have h₂ : MemLp (fun ξ : X => conj (dualLp q r g ξ j)) 2 volume :=
    ((Lp.memLp (dualLp q r g)).continuousLinearMap_comp P).continuousLinearMap_comp
      Complex.conjCLE.toContinuousLinearMap
  apply (h₁.integrable_mul h₂).congr
  filter_upwards [dualLp_ae q r g] with ξ h
  rw [h,coefficients,PiLp.smul_apply,PiLp.smul_apply,Complex.real_smul,
    Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

theorem pair_components (r : ℝ) (g : Spectrum q) (x : H G) :
    pair q r g x=∑ j : Fin d,
      (∫ ξ : X,coefficients G r x ξ j*conj (g ξ j)).re := by
  rw [pair_integral]
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  rw [integral_finsetSum Finset.univ (fun j _ => component_integrable q r g x j),
    Complex.re_sum]

/-- The J embedding is the exact order shift of this physical dual. -/
theorem pair_adjacent (r : ℝ) (g : Spectrum q) (x : H G) :
    pair q r g (J G x)=pair q (r+1) g x := by
  rw [pair_integral,pair_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [adjacent_coefficients G r x] with ξ h
  rw [h]

/-- Physical Schwartz test whose component spectrum is the actual
vector Fourier transform of its real velocity. -/
def spectrum (φ : Test q) : Spectrum q :=
  𝓕 (φ.postcompCLM (complexify d))

def componentSpectrum (g : Spectrum q) (j : Fin d) :
    QFAAdmissionSpectralPairing.ScalarTest d :=
  g.postcompCLM (QFAAdmissionReality.coordinate j)

theorem spectrum_inverse_component (φ : Test q) (y : X) (j : Fin d) :
    φ y j=((𝓕⁻ (componentSpectrum q (spectrum q φ) j) :
      QFAAdmissionSpectralPairing.ScalarTest d) y).re := by
  unfold spectrum componentSpectrum
  rw [← QFAAdmissionReality.fourier_postcomp,fourierInv_fourier_eq]
  rfl

/-- Literal real physical L² pairing, at every matching trace
coordinate, not just at almost every observation time. -/
theorem pair_physical (r : ℝ) (x : H G) (v : E) (h : Matches q r x v)
    (φ : Test q) :
    pair q r (spectrum q φ) x=∫ y : X,⟪v y,φ y⟫_ℝ := by
  rw [pair_components,trace_vector_pair v φ
    (componentSpectrum q (spectrum q φ)) (spectrum_inverse_component q φ)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with ξ hξ
  rw [hξ]
  rfl

/-- A physical solenoidal Schwartz test has transverse spectrum.
The derivative identity is valid on the entire Euclidean continuum,
so no restriction to annular tests or deletion of low modes occurs. -/
theorem spectrum_transverse (φ : Test q)
    (sol : ∀ y : X,∑ i : Fin d,
      D3_QFB.EnergyPath.dx (D3_QFB.EnergyPath.euclidean d) φ i y i=0) :
    ∀ ξ : X,⟪waveVector ξ,spectrum q φ ξ⟫_ℂ=0 := by
  let f (i : Fin d) : QFAAdmissionSpectralPairing.ScalarTest d :=
    (φ.postcompCLM (complexify d)).postcompCLM (QFAAdmissionReality.coordinate i)
  let e (i : Fin d) : X := EuclideanSpace.single i 1
  have hf (i : Fin d) : (𝓕 (f i) : QFAAdmissionSpectralPairing.ScalarTest d) =
      componentSpectrum q (spectrum q φ) i :=
    QFAAdmissionReality.fourier_postcomp _ _
  have der (i : Fin d) (y : X) :
      (∂_{e i} (f i)) y =
        (D3_QFB.EnergyPath.dx (D3_QFB.EnergyPath.euclidean d) φ i y i : ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,QFAAdmissionPlanarWork.dx_dTest]
    have h := ((QFAAdmissionReality.coordinate i).restrictScalars ℝ).hasFDerivAt.comp y
      ((complexify d).hasFDerivAt.comp y (φ.hasFDerivAt y))
    change fderiv ℝ (f i) y (e i)=_
    rw [h.fderiv]
    rfl
  have hz : (∑ i : Fin d,∂_{e i} (f i))=0 := by
    apply SchwartzMap.ext
    intro y
    simp only [SchwartzMap.sum_apply,SchwartzMap.zero_apply,der,← Complex.ofReal_sum,sol y,
      Complex.ofReal_zero]
  have hFour : (∑ i : Fin d,𝓕 (∂_{e i} (f i)))=0 := by
    have H := congrArg (fourierCLM ℂ (QFAAdmissionSpectralPairing.ScalarTest d)) hz
    simpa only [map_sum,map_zero,fourierCLM_apply] using H
  intro ξ
  have h := congrArg (fun z : QFAAdmissionSpectralPairing.ScalarTest d => z ξ) hFour
  simp only [SchwartzMap.sum_apply,SchwartzMap.zero_apply] at h
  have read (i : Fin d) :
      (𝓕 (∂_{e i} (f i)) : QFAAdmissionSpectralPairing.ScalarTest d) ξ =
        (2*Real.pi*Complex.I)*((ξ i:ℂ)*spectrum q φ ξ i) := by
    rw [SchwartzMap.fourier_lineDerivOp_eq,hf i,SchwartzMap.smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    change (2*Real.pi*Complex.I)*((inner ℝ ξ (e i):ℝ) •
      (spectrum q φ ξ i))=_
    rw [show inner ℝ ξ (e i)=ξ i by simp [e,EuclideanSpace.inner_single_right],
      Complex.real_smul]
  simp_rw [read,← Finset.mul_sum] at h
  have hc : (2*Real.pi*Complex.I:ℂ)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact QFAAdmissionEuclideanTriadSwap.wave_transverse ξ _
    ((mul_eq_zero.mp h).resolve_left hc)

/-- The nonlinear part of the actual Hilbert equation has exactly
the physical weak convection pairing, for the full Schwartz test.
The sign and Leray projection are fixed by the native graph. -/
theorem nonlinear_pair_physical (b : H G) (v : E)
    (matchMid : Matches q (s+1/2) b v) (φ : Test q)
    (sol : ∀ y : X,∑ i : Fin d,
      D3_QFB.EnergyPath.dx (D3_QFB.EnergyPath.euclidean d) φ i y i=0) :
    pair q (s-1) (spectrum q φ) (-(B b b))=
      ∫ y : X,∑ i : Fin d,v y i*
        ⟪v y,D3_QFB.EnergyPath.dx (D3_QFB.EnergyPath.euclidean d) φ i y⟫_ℝ := by
  rw [pair_integral,convection_vector_pair v φ
    (componentSpectrum q (spectrum q φ)) (spectrum_inverse_component q φ)]
  have he : (∫ ξ : X,⟪spectrum q φ ξ,coefficients G (s-1) (-(B b b)) ξ⟫_ℂ)=
      ∫ ξ : X,⟪spectrum q φ ξ,convForce v ξ⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [signed_convection_read q v b matchMid] with ξ h
    rw [h,project_pair q _ _ _ (spectrum_transverse q φ sol ξ)]
  rw [he]
  have hi (j : Fin d) : Integrable
      (fun ξ : X => convForce v ξ j*conj (componentSpectrum q (spectrum q φ) j ξ)) volume := by
    simp_rw [QFAAdmissionVectorMomentum.force_component_sum,Finset.sum_mul]
    exact integrable_finsetSum Finset.univ (fun i _ =>
      QFAAdmissionVectorMomentum.tensor_pair_integrable v i j _)
  simp only [PiLp.inner_apply,RCLike.inner_apply]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j),Complex.re_sum]

#check @signed_convection_read
#check @pair_adjacent
#check @pair_physical
#check @spectrum_transverse
#check @nonlinear_pair_physical

end
end AttackOnStokes.Bridges.O6EuclideanMomentumPairing
