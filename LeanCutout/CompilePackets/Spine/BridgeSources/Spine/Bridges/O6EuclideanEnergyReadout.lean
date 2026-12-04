import Spine.Bridges.O6PhysicalMidpoint
import Spine.Bridges.O6LocalFrontContinuation
import Spine.Bridges.QFAAdmissionReality
import Spine.Bridges.CriticalDuhamel
import Mathlib.Analysis.Fourier.LpSpace

/-!
# O6: literal Euclidean physical energy readout

Use the native inhomogeneous Euclidean Hilbert chart, with
m(ξ)=1+4π²|ξ|², throughout. The physical L² decoder is the
bounded raw-order multiplier, inverse Plancherel transform, and
real-part map. The scalar Hermitian theorem and the vector
coordinate Fourier adapter show that taking the real part loses
no information. No L¹ assumption, pointwise Fourier inversion,
spectral gap, or removal of low frequencies is needed.

This identifies the canonical graph trace with the original real
physical L² class, including the initial datum and the exact
homogeneous midpoint action on every reached slab. The physical
weak derivative and momentum identities and native Euclidean
cutoff family still require assembly. Fixed-law nonlinear
tightness remains open.

Source preparation, not a native compiler pass or certification.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6EuclideanEnergyReadout

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology InnerProductSpace FourierTransform ComplexConjugate BigOperators
open WeakQFDimensional DimensionalGGHMMSM
open QFAAdmissionGradient (CVec CL2 wholeFourier_norm)
open QFAAdmissionReality (coordinate coordinate_fourier)
noncomputable section

section Inverse

variable (d : ℕ)
local notation "X" => D3_QFB.EnergyPath.Vec d
local notation "E" => D3_QFB.EnergyPath.Field (D3_QFB.EnergyPath.euclidean d)

/-- Real-part readout on the actual finite-dimensional complex velocity. -/
def realPart : CVec d →L[ℝ] X :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin d =>
      Complex.reCLM.comp ((PiLp.proj 2 (fun _ : Fin d => ℂ) i).restrictScalars ℝ)))

theorem realPart_apply (z : CVec d) (i : Fin d) : realPart d z i=(z i).re := rfl

abbrev FT := Lp.fourierTransformₗᵢ X (CVec d)

/-- The literal inverse Fourier transform, followed by real-part
readout, is a bounded real-linear map on complex L². -/
def inverseReal : CL2 d →L[ℝ] E :=
  ((realPart d).compLpL 2 volume).comp
    ((FT d).symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)

/-- Scalar Hermitian reality gives vector reality after inverse
Plancherel. Reflection pulls back the exceptional set using the
actual negation-invariant Lebesgue measure. -/
theorem inverse_coordinate_real (b : CL2 d)
    (herm : ∀ᵐ ξ ∂(volume : Measure X),
      ∀ i : Fin d, b (-ξ) i=conj (b ξ i)) :
    ∀ᵐ y ∂(volume : Measure X),
      ∀ i : Fin d, conj (((FT d).symm b) y i)=((FT d).symm b) y i := by
  let z := (FT d).symm b
  have hz : (𝓕 z : CL2 d)=b := (FT d).apply_symm_apply b
  have scalar (i : Fin d) :
      ∀ᵐ y ∂(volume : Measure X), conj (z y i)=z y i := by
    let P := QFAAdmissionReality.coordinate i
    let a := P.compLp z
    have eq : (𝓕 a : QFAAdmissionReality.ScalarL2 d)=P.compLp b := by
      rw [← coordinate_fourier P z,hz]
    have h := P.coeFn_compLp b
    have href := (Measure.measurePreserving_neg
      (volume : Measure X)).quasiMeasurePreserving.ae h
    have hs : ∀ᵐ ξ ∂(volume : Measure X), conj (𝓕 a (-ξ))=𝓕 a ξ := by
      rw [eq]
      filter_upwards [h,href,herm] with ξ h₁ h₂ h₃
      change conj (P.compLp b (-ξ))=P.compLp b ξ
      rw [h₂,h₁]
      change conj (b (-ξ) i)=b ξ i
      rw [h₃ i,Complex.conj_conj]
    have hre := (EuclideanSobolev.real_iff_hermitian a).mpr hs
    filter_upwards [hre,P.coeFn_compLp z] with y hy hp
    change conj (a y)=a y at hy
    rw [hp] at hy
    exact hy
  exact ae_all_iff.mpr scalar

/-- Inverse Plancherel recovers exactly the original Hermitian spectral
class. The decoder does not project away any component of that class. -/
theorem wholeFourier_inverseReal (b : CL2 d)
    (herm : ∀ᵐ ξ ∂(volume : Measure X),
      ∀ i : Fin d, b (-ξ) i=conj (b ξ i)) :
    wholeFourier d (inverseReal d b)=b := by
  let z := (FT d).symm b
  have h : (complexify d).compLp (inverseReal d b)=z := by
    apply Lp.ext
    have hr := inverse_coordinate_real d b herm
    filter_upwards [(complexify d).coeFn_compLp (inverseReal d b),
      (realPart d).coeFn_compLp z,hr] with y hc hp hy
    change complexify d (inverseReal d b y)=z y
    change inverseReal d b y=realPart d (z y) at hp
    rw [hp]
    apply PiLp.ext
    intro i
    change (((realPart d (z y)) i:ℝ):ℂ)=z y i
    rw [realPart_apply]
    exact Complex.conj_eq_iff_re.mp (hy i)
  unfold wholeFourier
  rw [h]
  exact (FT d).apply_symm_apply b

theorem wholeFourier_injective : Function.Injective (wholeFourier d) := by
  intro u v huv
  have h : (complexify d).compLp u=(complexify d).compLp v :=
    (FT d).injective huv
  apply Lp.ext
  filter_upwards [(complexify d).coeFn_compLp u,
    (complexify d).coeFn_compLp v] with y hu hv
  have he : (complexify d).compLp u y=(complexify d).compLp v y :=
    congrArg (fun z : CL2 d => z y) h
  rw [hu,hv] at he
  apply PiLp.ext
  intro i
  exact Complex.ofReal_injective
    (congrArg (fun z : CVec d => z i) he)

end Inverse

section Graph

variable (q : ℕ)
local notation "d" => (q+2)
local notation "G" => FourierTrace.euclidean d
local notation "M" => D3_QFB.EnergyPath.euclidean d
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Euclidean.convection q

/-- Removal of the native inhomogeneous Sobolev weight at any
nonnegative real order is a bounded even Fourier multiplier. -/
def rawSymbol (r : ℝ) (hr : 0≤r) : Symbol G where
  g ξ := G.m ξ^(-r/2)
  mem := memLp_top_of_bound ((G.meas.pow measurable_const).aestronglyMeasurable) 1
    (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (zero_le_one.trans (G.one_le ξ)) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (G.one_le ξ) (by linarith))
  even ξ := by rw [G.even]

def rawLp (r : ℝ) (hr : 0≤r) : H G →L[ℝ] CL2 d :=
  (FourierTrace.solenoidal G).subtypeL.comp (multiplier G (rawSymbol q r hr))

theorem rawLp_ae (r : ℝ) (hr : 0≤r) (x : H G) :
    (fun ξ => rawLp q r hr x ξ)=ᵐ[volume] coefficients G r x :=
  multiplier_ae G (rawSymbol q r hr) x

theorem rawLp_hermitian (r : ℝ) (hr : 0≤r) (x : H G) :
    ∀ᵐ ξ ∂volume, ∀ i : Fin d, rawLp q r hr x (-ξ) i=
      conj (rawLp q r hr x ξ i) := by
  have h := (multiplier G (rawSymbol q r hr) x).property
  filter_upwards [h] with ξ hx
  exact hx.1

theorem rawLp_norm_le (r : ℝ) (hr : 0≤r) (x : H G) :
    ‖rawLp q r hr x‖≤‖x‖ := by
  change ‖rawLp q r hr x‖≤‖x.val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [rawLp_ae q r hr x] with ξ h
  rw [h,coefficients,norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (G.one_le ξ)) _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (G.one_le ξ) (by linarith))

/-- The actual physical L² field, not a Fourier-integral representative
requiring an extra L¹ hypothesis. -/
def decode (r : ℝ) (hr : 0≤r) : H G →L[ℝ] E :=
  (inverseReal d).comp (rawLp q r hr)

def Matches (r : ℝ) (x : H G) (v : E) : Prop :=
  (fun ξ => wholeFourier d v ξ)=ᵐ[volume] coefficients G r x

theorem decode_fourier (r : ℝ) (hr : 0≤r) (x : H G) :
    wholeFourier d (decode q r hr x)=rawLp q r hr x :=
  wholeFourier_inverseReal d _ (rawLp_hermitian q r hr x)

theorem decode_matches (r : ℝ) (hr : 0≤r) (x : H G) :
    Matches q r x (decode q r hr x) := by
  unfold Matches
  rw [decode_fourier]
  exact rawLp_ae q r hr x

theorem decode_unique (r : ℝ) (hr : 0≤r) (x : H G) (v : E)
    (h : Matches q r x v) : decode q r hr x=v := by
  apply wholeFourier_injective d
  rw [decode_fourier]
  exact Lp.ext ((rawLp_ae q r hr x).trans h.symm)

theorem decode_contract (r : ℝ) (hr : 0≤r) (x : H G) :
    ‖decode q r hr x‖≤‖x‖ := by
  calc
    ‖decode q r hr x‖ = ‖wholeFourier d (decode q r hr x)‖ :=
      (wholeFourier_norm d _).symm
    _ = ‖rawLp q r hr x‖ := by rw [decode_fourier]
    _ ≤ ‖x‖ := rawLp_norm_le q r hr x

/- The exact norm identity above gives the contraction directly. -/

theorem decode_dist (r : ℝ) (hr : 0≤r) (x y : H G) :
    dist (decode q r hr x) (decode q r hr y)≤dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact decode_contract q r hr (x-y)

theorem euclidean_embeddings {ν : ℝ} (hν : 0<ν) :
    CriticalLifetime.Embeddings G true hν := by
  intro T hT
  refine ⟨CriticalDuhamel.Euclidean.constant T ν,
    CriticalDuhamel.Euclidean.embedding q hT hν,?_⟩
  unfold CriticalDuhamel.Euclidean.constant
  positivity

theorem convection_diagonal (u : H G) :
    B u u=SpatialFlux.Euclidean.B q u u := by
  unfold CriticalDuhamel.Euclidean.convection NormalizedResponse.symmetrize
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply]
  module

theorem euclidean_cancel (u : H G) :
    ⟪CriticalMetric.Q (CriticalMetric.kinetic G) q
      (B (SpectralInterpolation.middle G u) (SpectralInterpolation.middle G u)),
      CriticalMetric.Q (CriticalMetric.kinetic G) q u⟫_ℝ=0 := by
  rw [convection_diagonal q]
  exact CriticalEuclidean.cancellation q u

/-- Exact ordinary kinetic calibration in the inhomogeneous chart. -/
theorem kinetic_eq {x : H G} {v : E} (matchTrace : Matches q s x v) :
    ENNReal.ofReal (‖v‖^2)=‖CriticalMetric.Q (CriticalMetric.kinetic G) q x‖ₑ^2 := by
  rw [← QFAAdmissionGradient.wholeSq_zero]
  unfold wholeSq
  have h := O6PhysicalMidpoint.moment_eq_energy G.μ
    (fun _ => (1:ℝ)) (fun ξ => ‖coefficients G s x ξ‖)
    (fun _ => zero_le_one) (fun _ => norm_nonneg _) q
  calc
    _ = ∫⁻ ξ, ENNReal.ofReal (‖coefficients G s x ξ‖^2) ∂G.μ := by
      apply lintegral_congr_ae
      filter_upwards [matchTrace] with ξ hξ
      simp only [pow_zero,one_mul,hξ]
    _ = SobolevProduct.energy G.μ (CriticalMetric.kinetic G).ρ q
        (fun ξ => ‖coefficients G s x ξ‖ₑ) := by
      simpa only [CriticalMetric.kinetic,one_pow,one_mul,ofReal_norm] using h
    _ = _ := CriticalMetric.energy (CriticalMetric.kinetic G) q x

/-- The high-order coordinate and its embedded trace encode the same
physical velocity at the midpoint. The true angular radius is used,
not the inhomogeneous weight. -/
theorem midpoint_eq (u : H G) (v : E) (matchHigh : Matches q s (J G u) v) :
    wholeSq d (q+1) v =
      ‖CriticalMetric.Q (CriticalMetric.physical G true) (q+1)
        (SpectralInterpolation.middle G u)‖ₑ^2 := by
  let w := SpectralInterpolation.middle G u
  let ρ := (CriticalMetric.physical G true).ρ
  let amp (ξ : FourierTrace.Euclidean d) :=
    ‖coefficients G (((q+1:ℕ):ℝ)/2) w ξ‖
  have hmiddle : (fun ξ => wholeFourier d v ξ)=ᵐ[volume]
      coefficients G (((q+1:ℕ):ℝ)/2) w := by
    have h : (((q+1:ℕ):ℝ)/2)=s+1/2 := by push_cast; ring
    rw [h]
    exact matchHigh.trans ((adjacent_coefficients G s u).trans
      (SpectralInterpolation.read_middle G s u).symm)
  calc
    _ = ∫⁻ ξ, ENNReal.ofReal (ρ ξ^(q+1)*amp ξ^2) ∂G.μ := by
      unfold wholeSq
      apply lintegral_congr_ae
      filter_upwards [hmiddle] with ξ h
      rw [show ρ ξ=2*Real.pi*‖ξ‖ from CriticalEuclidean.physical_length q ξ,
        h]
    _ = SobolevProduct.energy G.μ ρ (q+1)
        (fun ξ => ENNReal.ofReal (amp ξ)) :=
      O6PhysicalMidpoint.moment_eq_energy G.μ ρ amp
        (fun ξ => (CriticalMetric.physical G true).nonneg ξ)
        (fun ξ => norm_nonneg _) (q+1)
    _ = _ := by
      simpa only [ρ,amp,ofReal_norm,w] using
        CriticalMetric.energy (CriticalMetric.physical G true) (q+1) w

section Time

variable {ν : ℝ} (hν : 0<ν) (x : H G)

/-- One canonical physical trace for all reached finite horizons. -/
def physicalTrace (t : ℝ) : E :=
  decode q s (by positivity) (CriticalLifetime.velocity G true B hν x t)

theorem trace_on_slab {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G true (-B) hT hν z) :
    EqOn (physicalTrace q hν x)
      (fun t => decode q s (by positivity)
        (CriticalEndpoint.trace G hT z t)) (Icc 0 T) := by
  intro t ht
  unfold physicalTrace
  rw [← CriticalLifetime.velocity_eq G true B hν x
    (euclidean_embeddings q hν) hT z hi sol ht]

theorem trace_continuous {T : ℝ}
    (reach : CriticalLifetime.Reaches G true B hν x T) :
    ContinuousOn (physicalTrace q hν x) (Icc 0 T) := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  apply ((decode q s (by positivity)).continuous.comp_continuousOn
    (StokesEvaluation.trace_cont (scale G) hT z)).congr
  exact trace_on_slab q hν x hT z hi sol

theorem trace_initial {T : ℝ} (a : E) (ha : Matches q s x a)
    (reach : CriticalLifetime.Reaches G true B hν x T) :
    physicalTrace q hν x 0=a := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  have ht : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT.le⟩
  rw [trace_on_slab q hν x hT z hi sol ht]
  have h := StokesEvaluation.trace_primitive (scale G) hT z 0 ht
  have hz : CriticalEndpoint.trace G hT z 0=z.val.1 := by
    apply StokesCausality.injective_embedding G
    change J G (CriticalEndpoint.trace G hT z 0)=J G z.val.1
    simpa using h
  rw [hz,hi]
  exact decode_unique q s (by positivity) x a ha

theorem middle_on_slab {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G true (-B) hT hν z) :
    CriticalEndpoint.mid G z =ᵐ[volume.restrict (Icc 0 T)]
      CriticalLifetime.middleField G true B hν x := by
  have tr := CriticalLifetime.velocity_eq G true B hν x
    (euclidean_embeddings q hν) hT z hi sol
  filter_upwards [StokesEvaluation.trace_ae (scale G) hT z,
    ae_restrict_mem measurableSet_Icc] with t he ht
  have hv : CriticalLifetime.velocity G true B hν x t=J G (z.val.2.1 t) :=
    (tr ht).symm.trans he
  change SpectralInterpolation.middle G (z.val.2.1 t)=
    SpectralInterpolation.middle G
      (Function.invFun (J G) (CriticalLifetime.velocity G true B hν x t))
  rw [hv,Function.leftInverse_invFun (StokesCausality.injective_embedding G)]

/-- The actual Euclidean physical midpoint action agrees with the
native graph action on every reached slab, including low frequencies
and the exact viscosity normalization. -/
theorem trace_action_eq {T : ℝ}
    (reach : CriticalLifetime.Reaches G true B hν x T) :
    action M (wholeSq d (q+1)) ν (physicalTrace q hν x) (Icc 0 T)=
      O6LocalFrontContinuation.graphAction G true B hν q x T := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  unfold action O6LocalFrontContinuation.graphAction
  rw [Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=T))]
  apply lintegral_congr_ae
  filter_upwards [StokesEvaluation.trace_ae (scale G) hT z,
    middle_on_slab q hν x hT z hi sol,ae_restrict_mem measurableSet_Icc]
    with t he hm ht
  have h : Matches q s (J G (z.val.2.1 t)) (physicalTrace q hν x t) := by
    rw [trace_on_slab q hν x hT z hi sol ht,he]
    exact decode_matches q s (by positivity) _
  rw [midpoint_eq q _ _ h,← hm]
  unfold CriticalEndpoint.mid
  rw [← pow_mul,ENNReal.ofReal_div_of_pos (pow_pos hν 3),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] <;> norm_num

end Time
end Graph

#check @wholeFourier_inverseReal
#check @decode_matches
#check @decode_dist
#check @kinetic_eq
#check @midpoint_eq
#check @trace_initial
#check @trace_action_eq

end
end AttackOnStokes.Bridges.O6EuclideanEnergyReadout
