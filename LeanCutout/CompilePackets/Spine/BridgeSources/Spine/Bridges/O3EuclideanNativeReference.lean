import Spine.Bridges.O6EuclideanSpatialWitness
import Spine.Bridges.O3NativeBesselTime
import Spine.Bridges.O3EuclideanH1Tests
import Spine.Bridges.O3RestartAction

/-!
# O3: canonical small-data reference on the actual physical energy space

Reuse O6's Euclidean spatial readout. Symmetrizing the convection
does not change any nonlinear graph equation, since only its diagonal
is evaluated. Thus the original O3 canonical trace and the O6
physical trace describe the same graph.

The datum encoder uses the actual finite homogeneous charge and the
original L² field; the inhomogeneous chart adds no extra regularity
hypothesis. The physical midpoint charge is the original graph
action, with no totalization of an infinite charge.

This module supplies a candidate spatial reference and exact chart
calibrations. The unrestricted compact spacetime momentum equation
for that spatial readout is still an independent obligation. No
compiler verification or O3 closure is asserted.
-/
namespace AttackOnStokes.Bridges.O3EuclideanNativeReference

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate Topology
open WeakQFDimensional DimensionalGGHMMSM
open O6EuclideanEnergyReadout

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (n : ℕ)
local notation "d" => (n+2)
local notation "X" => D3_QFB.EnergyPath.Vec d
local notation "G" => FourierTrace.euclidean d
local notation "M" => D3_QFB.EnergyPath.euclidean d
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((n:ℝ)/2)
local notation "A" => SpatialFlux.Euclidean.B n
local notation "B" => CriticalDuhamel.Euclidean.convection n

/-- At every finite dimension the inhomogeneous critical weight
is controlled by the original kinetic and homogeneous weights. -/
theorem critical_weight_bound (z : X) :
    G.m z ^ s ≤ (2:ℝ)^s*(1+(2*Real.pi*‖z‖)^n) := by
  let r := 2*Real.pi*‖z‖
  let R := max 1 r
  have hr : 0≤r := by dsimp [r]; positivity
  have hR : 0≤R := (zero_le_one.trans (le_max_left 1 r))
  have h1 := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (le_max_left 1 r) 2
  have h2 := pow_le_pow_left₀ hr (le_max_right 1 r) 2
  have h : G.m z ≤ 2*R^2 := by
    change 1+4*Real.pi^2*‖z‖^2≤2*R^2
    have e : r^2=4*Real.pi^2*‖z‖^2 := by dsimp [r]; ring
    rw [← e]
    norm_num at h1
    linarith
  calc
    _ ≤ (2*R^2)^s :=
      Real.rpow_le_rpow (zero_le_one.trans (G.one_le z)) h (by positivity)
    _ = (2:ℝ)^s*R^n := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (sq_nonneg R),
        ← Real.rpow_natCast R 2,← Real.rpow_mul hR]
      congr 1
      rw [show (2:ℝ)*s=(n:ℝ) by ring,Real.rpow_natCast]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      change R^n≤1+r^n
      rcases le_total r 1 with h|h
      · rw [R,max_eq_left h,one_pow]
        exact le_add_of_nonneg_right (pow_nonneg hr _)
      · rw [R,max_eq_right h]
        exact le_add_of_nonneg_left zero_le_one

/-- The order-(d/2-1) normalized coordinate of the literal physical
L² datum is finite under its homogeneous critical charge. -/
theorem encoded_mem (a : E) (finite : wholeSq d n a < ⊤) :
    MemLp (fun z : X => G.m z^(s/2) • wholeFourier d a z) 2 volume := by
  let f := wholeFourier d a
  let g (z : X) := G.m z^(s/2) • f z
  let K : ℝ := (2:ℝ)^s
  have hg : AEStronglyMeasurable g volume :=
    (G.meas.pow measurable_const).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)
  refine ⟨hg,?_⟩
  have hkin : (∫⁻ z : X,ENNReal.ofReal (‖f z‖^2))<⊤ := by
    have h : wholeSq d 0 a<⊤ := by
      rw [QFAAdmissionGradient.wholeSq_zero]
      exact ENNReal.ofReal_lt_top
    simpa only [wholeSq,pow_zero,one_mul,f] using h
  have hbound (z : X) : ‖g z‖^2 ≤
      K*(‖f z‖^2+(2*Real.pi*‖z‖)^n*‖f z‖^2) := by
    have hp := zero_lt_one.trans_le (G.one_le z)
    dsimp only [g,K]
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),mul_pow,
      ← Real.rpow_mul_natCast hp.le,show (s/2)*(2:ℕ)=s by ring]
    exact (mul_le_mul_of_nonneg_right (critical_weight_bound n z) (sq_nonneg _)).trans_eq (by ring)
  have L : eLpNorm g 2 volume^2 ≤
      ENNReal.ofReal K*((∫⁻ z : X,ENNReal.ofReal (‖f z‖^2))+wholeSq d n a) := by
    rw [FluxNorm.square]
    have K0 : 0≤K := Real.rpow_nonneg (by norm_num) _
    calc
      _ ≤ ∫⁻ z : X, ENNReal.ofReal
          (K*(‖f z‖^2+(2*Real.pi*‖z‖)^n*‖f z‖^2)) := by
        apply lintegral_mono
        intro z
        rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbound z)
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul K0,ENNReal.ofReal_add (sq_nonneg _)
          (mul_nonneg (pow_nonneg (by positivity) _) (sq_nonneg _))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable
            ((Lp.aestronglyMeasurable f).norm.pow_const 2).aemeasurable)]
        rfl
  have hf : ENNReal.ofReal K*((∫⁻ z : X,ENNReal.ofReal (‖f z‖^2))+wholeSq d n a)<⊤ := by
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hkin,finite⟩)
  by_contra hn
  have e : eLpNorm g 2 volume=⊤ := top_unique (not_lt.mp hn)
  rw [e,ENNReal.top_pow (by decide : (2:ℕ)≠0)] at L
  exact (not_le_of_gt hf) L

/-- No independently chosen spectrum: construct the graph datum
from the actual weakly solenoidal physical L² field. -/
theorem encode_exists (a : E)
    (div : D3_QFB.EnergyPath.weakDiv M (fun x => a x))
    (finite : wholeSq d n a < ⊤) :
    ∃ x : H G, Matches n s x a := by
  have herm := QFAAdmissionReality.wholeFourier_reality a
  have transverse := QFAAdmissionTransverse.weakDiv_fourier_ae a
    (fun x => a x) Filter.EventuallyEq.rfl div
  have adm : ∀ᵐ z ∂volume,
      (∀ i : Fin d,wholeFourier d a (-z) i=conj (wholeFourier d a z i)) ∧
        ∑ i : Fin d,(z i:ℂ)*wholeFourier d a z i=0 := by
    filter_upwards [herm,transverse] with z hz ht
    refine ⟨fun i => ?_,ht⟩
    exact congrArg (fun w : FourierTrace.Velocity d => w i) hz
  obtain ⟨x,hx⟩ := FourierTrace.of_coefficients G s (wholeFourier d a)
    (encoded_mem n a finite) adm
  exact ⟨x,hx.symm⟩

/-- The physical critical charge is exactly the squared graph
admission norm, including the low frequencies. -/
theorem critical_charge {x : H G} {a : E} (ha : Matches n s x a) :
    wholeSq d n a = ‖CriticalMetric.Q (CriticalMetric.physical G true) n x‖ₑ^2 := by
  let W := CriticalMetric.physical G true
  calc
    _ = ∫⁻ z : X,ENNReal.ofReal (W.ρ z^n*‖coefficients G s x z‖^2) := by
      unfold wholeSq
      apply lintegral_congr_ae
      filter_upwards [ha] with z hz
      rw [hz,show W.ρ z=2*Real.pi*‖z‖ from CriticalEuclidean.physical_length n z]
    _ = SobolevProduct.energy G.μ W.ρ n
        (fun z => ‖coefficients G s x z‖ₑ) := by
      simpa only [ofReal_norm] using
        O6PhysicalMidpoint.moment_eq_energy G.μ W.ρ
          (fun z => ‖coefficients G s x z‖) W.nonneg (fun _ => norm_nonneg _) n
    _ = _ := CriticalMetric.energy W n x

variable {nu : ℝ} (hnu : 0<nu) (x : H G)
variable (small : CriticalDomainBudget.euclideanD n *
  ‖CriticalMetric.Q (CriticalMetric.physical G true) n x‖<nu)

/-- The literal original solved slab also solves the symmetrized
equation. Both use the same trace and high field. -/
theorem sym_solves {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T)
    (sol : CriticalEndpoint.solves G true (-A) hT hnu z) :
    CriticalEndpoint.solves G true (-B) hT hnu z := by
  unfold CriticalEndpoint.solves at sol ⊢
  filter_upwards [sol] with t ht
  simpa only [ContinuousLinearMap.neg_apply,convection_diagonal n] using ht

theorem sym_reach : O6EuclideanSpatialWitness.GlobalReach n hnu x := by
  intro T hT
  obtain ⟨z,hT',hi,sol,_,_,_⟩ := (CriticalGlobal.euclidean n hnu x small).1 T hT
  exact ⟨hT',z,hi,sym_solves n hnu hT' z sol⟩

/-- Trace equality uses a common solved slab at the given time,
not identification of two abstract Hilbert spaces. -/
theorem canonical_eq {t : ℝ} (ht : 0≤t) :
    CriticalLifetime.velocity G true B hnu x t =
      CriticalLifetime.velocity G true A hnu x t := by
  have hT : 0<t+1 := by linarith
  obtain ⟨z,hT',hi,sol,agree,_,_⟩ := (CriticalGlobal.euclidean n hnu x small).1 (t+1) hT
  have hmem : t∈Icc 0 (t+1) := ⟨ht,by linarith⟩
  have H := CriticalLifetime.velocity_eq G true B hnu x
    (euclidean_embeddings n hnu) hT' z hi (sym_solves n hnu x hT' z sol) hmem
  exact H.symm.trans (agree hmem)

abbrev reference := physicalTrace n hnu x

theorem reference_matches {t : ℝ} (ht : 0≤t) :
    Matches n s (CriticalLifetime.velocity G true A hnu x t) (reference n hnu x t) := by
  unfold physicalTrace
  rw [canonical_eq n hnu x small ht]
  exact decode_matches n s (by positivity) _

/-- The O6 spatial witness supplies the actual L² trace, the original
gradients, and exact kinetic energy equality for this same graph.
The momentum equation is deliberately not included in this assertion. -/
theorem spatial_reference (a : E) (ha : Matches n s x a) :
    Nonempty (O6EuclideanSpatialWitness.SpatialReadout n hnu x a) :=
  O6EuclideanSpatialWitness.spatialReadout_exists n hnu x a ha
    (sym_reach n hnu x small)

/-- Exact midpoint charge on almost every time of the same reference.
This identifies the action before any conversion from ENNReal. -/
theorem midpoint_reference :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      wholeSq d (n+1) (reference n hnu x t) =
        ‖CriticalMetric.Q (CriticalMetric.physical G true) (n+1)
          (CriticalLifetime.middleField G true A hnu x t)‖ₑ^2 := by
  filter_upwards [O6EuclideanSpatialWitness.trace_matches_high n hnu x
    (sym_reach n hnu x small),ae_restrict_mem measurableSet_Ici] with t ht ht0
  rw [midpoint_eq n _ _ ht]
  have H : SpectralInterpolation.middle G
      (O6EuclideanSpatialWitness.highField n hnu x t) =
      CriticalLifetime.middleField G true A hnu x t := by
    change SpectralInterpolation.middle G (Function.invFun (J G)
      (CriticalLifetime.velocity G true B hnu x t)) =
      SpectralInterpolation.middle G (Function.invFun (J G)
        (CriticalLifetime.velocity G true A hnu x t))
    rw [canonical_eq n hnu x small ht0]
  rw [H]

/-- The existing physical action cap applies to the actual decoded
reference. No separate critical-norm finiteness premise is added. -/
theorem reference_action_cap {D : ℝ} (hD : 0<D)
    (hCD : CriticalDomainBudget.euclideanD n≤D)
    (margin : D*‖CriticalMetric.Q (CriticalMetric.physical G true) n x‖<nu/2) :
    action M (wholeSq d (n+1)) nu (reference n hnu x) (Ioi 0) ≤ tailCap D := by
  let f (t : ℝ) := ‖CriticalMetric.Q (CriticalMetric.physical G true) (n+1)
    (CriticalLifetime.middleField G true A hnu x t)‖^4
  have cap := O3RestartAction.euclidean_cap n hnu hD x hCD margin
  have he : ∀ᵐ t ∂volume.restrict (Ioi 0),
      (wholeSq d (n+1) (reference n hnu x t))^2 = ENNReal.ofReal (f t) := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
      (midpoint_reference n hnu x small)] with t ht
    rw [ht,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (sq_nonneg _)]
    congr 1
    dsimp [f]
    ring
  unfold action
  calc
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (f t)/ENNReal.ofReal (nu^3) := by
      apply lintegral_congr_ae
      filter_upwards [he] with t ht
      rw [ht]
    _ ≤ _ := O3RestartAction.normalized_reference_cap hnu hD cap.1
      (fun _ => by positivity) cap.2

/-- The order-(d/2-1) restart datum is in the actual native graph
half-margin sector whenever its physical charge satisfies O3. -/
theorem margin_of_charge {a : E} (ha : Matches n s x a)
    {D : ℝ} (hD : 0<D) (h : wholeSq d n a < criticalThreshold D nu) :
    D*‖CriticalMetric.Q (CriticalMetric.physical G true) n x‖<nu/2 := by
  rw [critical_charge n ha,criticalThreshold,← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)] at h
  have hn := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at hn
  have H := (sq_lt_sq₀ (norm_nonneg _)
    (div_nonneg hnu.le (by positivity : 0≤2*D))).mp hn
  have H' := (lt_div_iff₀ (show 0<2*D by positivity)).mp H
  nlinarith only [H']

section Decoded

open O3BesselJetMultipliers (jetTwo jetTwo_ae symbol angular weight_pos)
open O3BesselJetReadout (realTwo realPoint readout_native)
open O3DecodedJetTrajectory (decoded decoded_dx)

private abbrev Q (t : ℝ) :=
  O3NativeBesselTime.targetChart n hnu x small t

/-- All the Bessel jet coordinates refer to the same physical
frequency coefficients as the native critical graph. -/
theorem chart_jet_ae {t : ℝ} (ht : 0<t) (j : Option (Fin d)) :
    (fun z => jetTwo d j (Q n hnu x small t).val z)=ᵐ[volume]
      fun z => angular d j z • wholeFourier d (reference n hnu x t) z := by
  filter_upwards [jetTwo_ae d j (Q n hnu x small t).val,
    O3NativeBesselTime.chart_ae n hnu x small (d+2) ht,
    reference_matches n hnu x small ht.le] with z hj hq hv
  rw [hj,hq,hv]
  change symbol d j z • (O3WeightedCompactCore.weight d (d+2) z •
    FourierTrace.coefficients G s (CriticalLifetime.velocity G true A hnu x t) z) =
    angular d j z • FourierTrace.coefficients G s
      (CriticalLifetime.velocity G true A hnu x t) z
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
  unfold symbol
  rw [div_mul_cancel₀ _ (by exact_mod_cast (weight_pos d z).ne')]

private theorem physical_jet_eq (j : Option (Fin d)) (q : O3WeightedCompactCore.Spectrum d)
    (a : E) (he : jetTwo d j q=wholeFourier d a) :
    realTwo d j q=a := by
  change O3EuclideanH1Tests.invert d (jetTwo d j q)=a
  rw [he,O3EuclideanH1Tests.invert_wholeFourier]

/-- Every positive-time physical trace slice is the literal decoded
reference. This is equality a.e. of representatives of the SAME
L² element, not merely equality of their norms. -/
theorem decoded_reference_ae {t : ℝ} (ht : 0<t) :
    (fun z => reference n hnu x t z)=ᵐ[volume]
      decoded d (O3NativeBesselTime.targetChart n hnu x small) t := by
  have he : jetTwo d none (Q n hnu x small t).val=
      wholeFourier d (reference n hnu x t) := by
    apply Lp.ext
    simpa only [angular,one_smul] using chart_jet_ae n hnu x small ht none
  have read := readout_native d (by omega) (Q n hnu x small t) none
  rw [physical_jet_eq n none _ _ he] at read
  exact read

/-- The exact original energy gradients agree with the classical
decoded derivatives at almost every positive time. No derivative
trace at the restart time is required. -/
theorem decoded_gradient_ae (a : E)
    (R : O6EuclideanSpatialWitness.SpatialReadout n hnu x a) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),∀ i : Fin d,
      R.grad t i=ᵐ[volume] D3_QFB.EnergyPath.dx M
        (decoded d (O3NativeBesselTime.targetChart n hnu x small) t) i := by
  have sub : volume.restrict (Ioi (0:ℝ))≤volume.restrict (Ici 0) :=
    Measure.restrict_mono Ioi_subset_Ici_self le_rfl
  filter_upwards [ae_mono sub (O6EuclideanSpatialWitness.trace_matches_high n hnu x
    (sym_reach n hnu x small)),ae_restrict_mem measurableSet_Ioi] with t hm ht
  intro i
  have he : jetTwo d (some i) (Q n hnu x small t).val =
      wholeFourier d (O6EuclideanSpatialWitness.gradPath n hnu x i t) := by
    apply Lp.ext
    exact (chart_jet_ae n hnu x small ht (some i)).trans
      ((O6EuclideanDissipation.derivativeRead_matches n i _ _ hm).symm)
  have read := readout_native d (by omega) (Q n hnu x small t) (some i)
  rw [physical_jet_eq n (some i) _ _ he] at read
  have read' : (fun z => O6EuclideanSpatialWitness.gradPath n hnu x i t z)=ᵐ[volume]
      D3_QFB.EnergyPath.dx M
        (decoded d (O3NativeBesselTime.targetChart n hnu x small) t) i := by
    filter_upwards [read] with z hz
    rw [hz]
    exact (decoded_dx d (by omega) (Q n hnu x small t) i z).symm
  exact (R.gradRep i t).symm.trans read'

end Decoded

#check @decoded_reference_ae
#check @decoded_gradient_ae
#check @margin_of_charge
#check @encode_exists
#check @critical_charge
#check @canonical_eq
#check @spatial_reference
#check @midpoint_reference
#check @reference_action_cap

end
end AttackOnStokes.Bridges.O3EuclideanNativeReference
