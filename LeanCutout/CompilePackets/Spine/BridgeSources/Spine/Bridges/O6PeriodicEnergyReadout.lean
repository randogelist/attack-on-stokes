import Spine.Bridges.O6PeriodicActionClosure
import Spine.Bridges.O4PeriodicPhysicalData
import Spine.Bridges.O2PeriodicKineticDecay
import Spine.Bridges.O5_PhysicalChargeMeasurability

/-!
# O6: physical periodic L² synthesis from the native graph trace

On the registered homogeneous nonzero-lattice model, complete the
finite Fourier syntheses in the *original* physical Haar L² space.
The vector Parseval identity gives a contraction at every nonnegative
Sobolev order, and all Fourier coefficients survive completion.

This supplies a canonical continuous physical energy trace on reached
slabs (and globally if every horizon is reached). In particular no
existence of a pointwise smooth Fourier synthesis is assumed in the
energy-space readout. The weak-gradient, spacetime representative and
full physical momentum identities remain to be assembled to construct
EnergyPath.Witness. Fixed-law nonlinear tightness remains open.

Source preparation, not a native work pass or certification.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicEnergyReadout

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology BigOperators InnerProductSpace Interval
open WeakQFDimensional DimensionalGGHMMSM
open O6PeriodicGraphLift O6PeriodicCutoffCalibration O6PeriodicActionClosure
open O6PeriodicModalEquation
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (q : ℕ)
local notation "G" => FourierTrace.periodic (q+2) true
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Periodic.convection q true

/-- All physical Fourier coefficients agree, including the zero mode. -/
def Matches (r : ℝ) (x : H G) (v : E) : Prop :=
  torusFourier (q+2) v 0 = 0 ∧
  ∀ k : FourierTrace.Lattice (q+2),
    torusFourier (q+2) v k.val = modeRead q true r k x

theorem fourier_sub (v w : E) (k : ModifiedNSE.Mode (q+2)) :
    torusFourier (q+2) (v-w) k =
      torusFourier (q+2) v k - torusFourier (q+2) w k := by
  unfold torusFourier
  rw [← integral_sub
    (O2PeriodicKineticCalibration.fourier_integrable (q+2) v k)
    (O2PeriodicKineticCalibration.fourier_integrable (q+2) w k)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v w] with y hy
  rw [hy,map_sub,smul_sub]

theorem matches_sub (r : ℝ) {x y : H G} {v w : E}
    (hv : Matches q r x v) (hw : Matches q r y w) :
    Matches q r (x-y) (v-w) := by
  refine ⟨?_,?_⟩
  · rw [fourier_sub q, hv.1,hw.1,sub_zero]
  · intro k
    rw [fourier_sub q,hv.2 k,hw.2 k,map_sub]

/-- Parseval separates physical L² fields; no a.e. choice of inverse
Fourier representative is needed for uniqueness. -/
theorem fourier_injective {v w : E}
    (h : ∀ k : ModifiedNSE.Mode (q+2),
      torusFourier (q+2) v k = torusFourier (q+2) w k) : v=w := by
  have H := (O2PeriodicKineticDecay.vector_parseval (q+2) (v-w)).tsum_eq
  have hz (k : ModifiedNSE.Mode (q+2)) :
      ‖torusFourier (q+2) (v-w) k‖^2=0 := by
    rw [fourier_sub q,h k,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  simp_rw [hz,tsum_zero] at H
  have hnorm : ‖v-w‖=0 := by nlinarith [norm_nonneg (v-w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem matches_unique (r : ℝ) {x : H G} {v w : E}
    (hv : Matches q r x v) (hw : Matches q r x w) : v=w := by
  apply fourier_injective q
  intro k
  by_cases hk : k=0
  · subst k
    exact hv.1.trans hw.1.symm
  · exact (hv.2 ⟨k,hk⟩).trans (hw.2 ⟨k,hk⟩).symm

/-- The nonzero lattice norm dominates the physical kinetic norm at
any nonnegative Sobolev order. This also applies to differences. -/
theorem matches_norm_le (r : ℝ) (hr : 0 ≤ r)
    {x : H G} {v : E} (h : Matches q r x v) : ‖v‖ ≤ ‖x‖ := by
  let f (k : ModifiedNSE.Mode (q+2)) : ℝ≥0∞ :=
    ENNReal.ofReal (‖torusFourier (q+2) v k‖^2)
  have f0 : f 0=0 := by simp [f,h.1]
  have hp := O2PeriodicKineticDecay.vector_parseval (q+2) v
  have he : ENNReal.ofReal (‖v‖^2) = ∫⁻ k, f k ∂Measure.count := by
    rw [← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun _ => sq_nonneg _) hp.summable,lintegral_count]
    rfl
  have hn : ENNReal.ofReal (‖x‖^2) =
      ∫⁻ k : FourierTrace.Lattice (q+2), ‖x.val k‖ₑ^2 ∂Measure.count := by
    change ENNReal.ofReal (‖x.val‖^2) = _
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,Lp.enorm_def,FluxNorm.square]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖x‖)).mp
  rw [he,hn,SpatialFlux.Periodic.omit_zero f f0]
  apply lintegral_mono
  intro k
  dsimp only [f]
  rw [h.2 k,modeRead_apply,coefficients,norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (G.one_le k)) _)]
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg (x.val k))]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (by positivity)
  have hm : G.m k^(-r/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (G.one_le k) (by linarith)
  exact mul_le_of_le_one_left (norm_nonneg _) hm

theorem matches_dist_le (r : ℝ) (hr : 0 ≤ r)
    {x y : H G} {v w : E}
    (hv : Matches q r x v) (hw : Matches q r y w) :
    dist v w ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact matches_norm_le q r hr (matches_sub q r hv hw)

/-- Reuse the finite smooth physical synthesis already constructed in
O4, at any real spectral order. -/
theorem finite_matches_exists (r : ℝ) (x : H G)
    (hx : x ∈ O4PeriodicReference.dataCore q) :
    ∃ v : E, Matches q r x v := by
  let c := O4PeriodicPhysicalData.raw q r x
  have hc : D2_TORUS.Primes.Constraint c :=
    O4PeriodicPhysicalData.finite_constraint q hx r
  let u := ModifiedNSE.PhysicalFourierSynthesis.field c
  have hu := D2_TORUS.reconstructed_admissible hc
  let f : C(UnitAddTorus (Fin (q+2)), D3_QFB.EnergyPath.Vec (q+2)) :=
    ⟨u,ModifiedNSE.InitialEnergy.continuous_of_admissible hu⟩
  let v : E := f.toLp 2 M.μ ℝ
  have rep : (fun y => v y) =ᵐ[M.μ] u :=
    ContinuousMap.coeFn_toLp M.μ f
  have coeff (k : ModifiedNSE.Mode (q+2)) (i : Fin (q+2)) :
      (torusFourier (q+2) v k) i = c k i := by
    rw [coefficient_of_rep v u rep]
    exact congrArg (fun z : ModifiedNSE.Coeff (q+2) => z k i)
      (D2_TORUS.reconstructed_coeff hc)
  refine ⟨v,?_,?_⟩
  · apply PiLp.ext
    intro i
    rw [coeff]
    simp [c,O4PeriodicPhysicalData.raw]
  · intro k
    apply PiLp.ext
    intro i
    rw [coeff,modeRead_apply]
    exact O4PeriodicPhysicalData.raw_nonzero q r x k.val k.property i

/-- Completion in the original L² space. The finite-band approximants
converge strongly because their synthesis maps are contractive on
differences by Parseval. The result applies to every native datum. -/
theorem matches_exists (r : ℝ) (hr : 0 ≤ r) (x : H G) :
    ∃ v : E, Matches q r x v := by
  classical
  let p (n : ℕ) := StokesSpectrum.P G n x
  have hp (n : ℕ) : p n ∈ O4PeriodicReference.dataCore q :=
    ⟨n,proj_idem G n x⟩
  choose v hv using fun n => finite_matches_exists q r (p n) (hp n)
  have hconv : Tendsto p atTop (𝓝 x) := (FourierTrace.scale G).strong x
  have hC : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hconv.cauchySeq ε hε
    refine ⟨N,?_⟩
    intro m hm n hn
    exact (matches_dist_le q r hr (hv m) (hv n)).trans_lt (hN m hm n hn)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨u,?_,?_⟩
  · have H := (DimensionalGGHMMSM.O5.torusFourier_continuous (q+2) 0).continuousAt.tendsto.comp hu
    have H0 : Tendsto (fun n => torusFourier (q+2) (v n) 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr (fun n => (hv n).1.symm)
    exact tendsto_nhds_unique H H0
  · intro k
    have H := (DimensionalGGHMMSM.O5.torusFourier_continuous
      (q+2) k.val).continuousAt.tendsto.comp hu
    have H1 := (modeRead q true r k).continuous.continuousAt.tendsto.comp hconv
    exact tendsto_nhds_unique H (H1.congr (fun n => ((hv n).2 k).symm))

def decodeL2 (r : ℝ) (hr : 0 ≤ r) (x : H G) : E :=
  (matches_exists q r hr x).choose

theorem decodeL2_matches (r : ℝ) (hr : 0 ≤ r) (x : H G) :
    Matches q r x (decodeL2 q r hr x) :=
  (matches_exists q r hr x).choose_spec

theorem decodeL2_lipschitz (r : ℝ) (hr : 0 ≤ r) :
    LipschitzWith 1 (decodeL2 q r hr) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [NNReal.coe_one,one_mul] using
    matches_dist_le q r hr (decodeL2_matches q r hr x) (decodeL2_matches q r hr y)

/-- One actual physical energy trace; the graph need not be smooth
at the endpoints of its observation intervals for this readout. -/
def physicalTrace {ν : ℝ} (hν : 0 < ν) (x : H G) (t : ℝ) : E :=
  decodeL2 q s (by positivity)
    (CriticalLifetime.velocity G false B hν x t)

theorem physicalTrace_on_slab {ν T : ℝ} (hν : 0 < ν) (x : H G) (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G false (-B) hT hν z) :
    EqOn (physicalTrace q hν x)
      (fun t => decodeL2 q s (by positivity)
        (CriticalEndpoint.trace G hT z t)) (Icc 0 T) := by
  intro t ht
  unfold physicalTrace
  rw [CriticalLifetime.velocity_eq G false B hν x
    (periodic_embeddings q true hν) hT z hi sol ht]

theorem physicalTrace_continuousOn_reached {ν T : ℝ} (hν : 0 < ν)
    (x : H G) (reach : CriticalLifetime.Reaches G false B hν x T) :
    ContinuousOn (physicalTrace q hν x) (Icc 0 T) := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  apply ((decodeL2_lipschitz q s (by positivity)).continuous.comp_continuousOn
    (StokesEvaluation.trace_cont (FourierTrace.scale G) hT z)).congr
  exact physicalTrace_on_slab q hν x hT z hi sol

/-- Strong physical trace at zero on any reached slab, with the original
datum recognized by its literal Fourier coefficients. -/
theorem physicalTrace_initial {ν T : ℝ} (hν : 0 < ν)
    (x : H G) (a : E) (ha : Matches q s x a)
    (reach : CriticalLifetime.Reaches G false B hν x T) :
    physicalTrace q hν x 0 = a := by
  obtain ⟨hT,z,hi,sol⟩ := reach
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  rw [physicalTrace_on_slab q hν x hT z hi sol ht]
  have he := StokesEvaluation.trace_primitive (FourierTrace.scale G) hT z 0 ht
  have hz : CriticalEndpoint.trace G hT z 0=z.val.1 := by
    apply StokesCausality.injective_embedding G
    change J G (CriticalEndpoint.trace G hT z 0)=J G z.val.1
    simpa using he
  rw [hz,hi]
  exact matches_unique q s (decodeL2_matches q s (by positivity) x) ha

#check @matches_exists
#check @decodeL2_lipschitz
#check @physicalTrace_continuousOn_reached
#check @physicalTrace_initial

end
end AttackOnStokes.Bridges.O6PeriodicEnergyReadout
