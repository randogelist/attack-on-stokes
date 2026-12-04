import Spine.Bridges.O6PeriodicGraphLift
import Spine.Bridges.O6PhysicalMidpoint

/-!
# O6: literal periodic cutoff action and local continuation

The original Galerkin tower supplies the finite Fourier fields, their
native time graphs and the exact projected nonlinear hits. Calibrate
the homogeneous midpoint multiplier by the physical angular radius
and compare the action of these hits with the original tower budget.

The resulting local action transfer is required only on already
reached unprojected slabs. The canonical native graph then reaches
every finite horizon for data with cofinally bounded cutoff budgets.

This is conditional source preparation: fixed-law tightness at the
prescribed viscosity, and the original-trace physical global weak-path
readout, are still separate obligations. No compiler pass, kernel
certification or unconditional measure-one theorem is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicActionClosure

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology Interval InnerProductSpace BigOperators
open CriticalMetric CriticalEndpoint CriticalLifetime
open O6PeriodicCutoffCalibration O6PeriodicModalEquation
open O6PeriodicGraphLift O6BandActionTransfer O6ProjectedResponse
open O6PrefixExhaustion O6LocalFrontContinuation
open WeakQFDimensional DimensionalGGHMMSM
open GraphData AttackOnStokes
noncomputable section

variable (q : ℕ) (hom : Bool)
local notation "G" => FourierTrace.periodic (q+2) hom
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Periodic.convection q hom
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "midQ" => CriticalMetric.Q (physical G (!hom)) (q+1)

theorem physical_radius (k : FourierTrace.Lattice (q+2)) :
    (physical G (!hom)).ρ k =
      O2PeriodicSignedWork.waveRadius (q+2) k.val := by
  have hn : ‖WeakQFDimensional.latticeVector (q+2) k.val‖^2 =
      (ModifiedNSE.latticeSq k.val:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold WeakQFDimensional.latticeVector ModifiedNSE.latticeSq
    push_cast <;> rfl
  change Real.sqrt (StokesSpectrum.wave G (!hom) k) = _
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (O2PeriodicSignedWork.waveRadius_nonneg (q+2) k.val)).mp
  rw [Real.sq_sqrt (StokesSpectrum.wave_nonneg G (!hom) k),
    O6PeriodicGraphLift.wave_eq q hom,O2PeriodicSignedWork.waveRadius,mul_pow,hn]
  unfold latticeEigen ModifiedNSE.latticeSq
  push_cast <;> ring

section Cutoff
variable {ν : ℝ} {a : ModifiedNSE.Coeff (q+2)}
variable (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ)

/-- At every nonnegative time, the literal MMSM Fourier coefficient
and the native high-order graph slice decode the same old tower. -/
theorem tower_coefficients_agree (t : ℝ) (ht : 0 ≤ t)
    (k : ModifiedNSE.Mode (q+2)) :
    torusFourier (q+2) (towerField g N t) k =
      CriticalPeriodic.raw q hom (towerHigh q hom g N t) k := by
  rw [towerHigh_readout q hom g N ht]
  apply PiLp.ext
  intro i
  exact towerField_coeff g N ht k i

/-- Exact homogeneous midpoint calibration. The zero lattice mode
is excluded in both formulations and vanishes on the actual tower. -/
theorem tower_midpoint_eq (t : ℝ) (ht : 0 ≤ t) :
    torusSq (q+2) (q+1) (towerField g N t) =
      ‖midQ (SpectralInterpolation.middle G (towerHigh q hom g N t))‖ₑ^2 := by
  let U := towerHigh q hom g N t
  let w := SpectralInterpolation.middle G U
  let f (k : ModifiedNSE.Mode (q+2)) : ℝ≥0∞ :=
    ENNReal.ofReal (O2PeriodicSignedWork.waveRadius (q+2) k^(q+1) *
      ‖torusFourier (q+2) (towerField g N t) k‖^2)
  have f0 : f 0=0 := by
    dsimp only [f]
    rw [tower_coefficients_agree q hom g N t ht,CriticalPeriodic.raw_zero]
    simp
  have hm (k : FourierTrace.Lattice (q+2)) :
      coefficients G (((q+1:ℕ):ℝ)/2) w k =
        CriticalPeriodic.raw q hom U k.val := by
    have e := Measure.ae_count_iff.mp (SpectralInterpolation.read_middle G s U) k
    have h : (((q+1:ℕ):ℝ)/2) = s+1/2 := by push_cast; ring
    rw [h]
    exact e.trans (CriticalPeriodic.raw_sub q hom U k).symm
  let ρ (k : FourierTrace.Lattice (q+2)) := (physical G (!hom)).ρ k
  let amp (k : FourierTrace.Lattice (q+2)) :=
    ‖coefficients G (((q+1:ℕ):ℝ)/2) w k‖
  calc
    _ = ∫⁻ k, f k ∂Measure.count := by
      rw [lintegral_count]
      unfold torusSq
      apply tsum_congr
      intro k
      by_cases hk : k=0
      · subst k
        simpa only [if_pos rfl] using f0.symm
      · simp only [hk,if_false,f,O2PeriodicSignedWork.waveRadius]
    _ = ∫⁻ k : FourierTrace.Lattice (q+2), f k.val ∂Measure.count :=
      SpatialFlux.Periodic.omit_zero f f0
    _ = ∫⁻ k : FourierTrace.Lattice (q+2),
          ENNReal.ofReal (ρ k^(q+1)*(amp k)^2) ∂Measure.count := by
      apply lintegral_congr
      intro k
      dsimp only [f,ρ,amp]
      rw [physical_radius q hom k,hm k,
        tower_coefficients_agree q hom g N t ht k.val]
    _ = SobolevProduct.energy G.μ ρ (q+1)
        (fun k => ENNReal.ofReal (amp k)) :=
      O6PhysicalMidpoint.moment_eq_energy G.μ ρ amp
        (fun k => (physical G (!hom)).nonneg k)
        (fun k => norm_nonneg _) (q+1)
    _ = _ := by
      simpa only [ρ,amp,ofReal_norm,w,U] using
        CriticalMetric.energy (physical G (!hom)) (q+1) w

variable {T c : ℝ} {hT : 0 < T} {hν : 0 < ν}
variable (emb : Bounded G (!hom) hT hν c) (hc : 0 ≤ c)

/-- The normalized graph action equals the physical action of the
actual old Galerkin tower, not a rescaled surrogate observable. -/
theorem tower_slabAction_eq (u : Data G T)
    (read : ((GraphData.solve G (!hom) hT hν u).val.2.1 : ℝ → H G)
      =ᵐ[volume.restrict (Icc 0 T)] towerHigh q hom g N) :
    slabAction G emb hc q u = normalizedTowerBudget g T N := by
  rw [slabAction_integral,← tower_action_eq g T N]
  have hq : (q+2)-1=q+1 := by omega
  rw [hq]
  unfold DimensionalGGHMMSM.action
  apply lintegral_congr_ae
  filter_upwards [read,ae_restrict_mem measurableSet_Icc] with t he ht
  unfold GraphData.mid
  rw [he,tower_midpoint_eq q hom g N t ht.1,
    ENNReal.ofReal_div_of_pos (pow_pos hν 3),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,← pow_mul] <;> norm_num

end Cutoff

section Reached
variable {ν : ℝ} (hν : 0 < ν)

theorem periodic_embeddings : Embeddings G (!hom) hν := by
  intro T hT
  refine ⟨CriticalDuhamel.Periodic.constant hom ν,
    CriticalDuhamel.Periodic.embedding q hom hT hν,?_⟩
  unfold CriticalDuhamel.Periodic.constant
  positivity

theorem periodic_cancel (u : H G) :
    ⟪CriticalMetric.Q (kinetic G) q
      (B (SpectralInterpolation.middle G u) (SpectralInterpolation.middle G u)),
      CriticalMetric.Q (kinetic G) q u⟫_ℝ = 0 := by
  rw [convection_diagonal q hom]
  exact CriticalPeriodic.cancellation q hom u

/-- The selected middle field on the reached front agrees a.e. with
the native middle field of this exact solved slab. -/
theorem reached_middle_eq (x : H G) {T : ℝ} (hT : 0 < T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G (!hom) (-B) hT hν z) :
    CriticalEndpoint.mid G z =ᵐ[volume.restrict (Icc 0 T)]
      middleField G (!hom) B hν x := by
  have tr := CriticalLifetime.velocity_eq G (!hom) B hν x
    (periodic_embeddings q hom hν) hT z hi sol
  filter_upwards [StokesEvaluation.trace_ae (FourierTrace.scale G) hT z,
    ae_restrict_mem measurableSet_Icc] with t he ht
  have hv : CriticalLifetime.velocity G (!hom) B hν x t = J G (z.val.2.1 t) :=
    (tr ht).symm.trans he
  change SpectralInterpolation.middle G (z.val.2.1 t) =
    SpectralInterpolation.middle G
      (Function.invFun (J G) (CriticalLifetime.velocity G (!hom) B hν x t))
  rw [hv,Function.leftInverse_invFun (StokesCausality.injective_embedding G)]

/-- The original radius-indexed Galerkin action converges to the
canonical reached graph action. All projection and action readouts
are constructed above; the only initial identification is the given
exact weighted encoding of the original coefficient datum. -/
theorem periodic_local_action_tendsto
    {a : ModifiedNSE.Coeff (q+2)}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a)
    (x : H G)
    (initial : ∀ k : FourierTrace.Lattice (q+2),
      modeRead q hom s k x=vec a k.val)
    {T : ℝ} (reach : Reaches G (!hom) B hν x T) :
    Tendsto (fun N => normalizedTowerBudget g T N) atTop
      (𝓝 (graphAction G (!hom) B hν q x T)) := by
  classical
  obtain ⟨hT,z,hi,sol⟩ := reach
  obtain ⟨c,emb,hc⟩ := periodic_embeddings q hom hν T hT
  let y := slabData q hom hT hν z
  have hy : criticalDuhamelGraph (quadratic G emb hc B) y =
      (ResponseCoordinates.coordinates G hν).symm (x,0) := by
    have h := hit_of_solved_slab q hom hT hν emb hc B z sol
    rw [hi] at h
    exact h
  choose u hit read using fun N : ℕ =>
    tower_normalized_hit q hom hT hν g N emb hc x initial
  have hconv := reindexed_band_actions_tendsto (q+2) hom emb hc B
    (NormalizedResponse.symm (SpatialFlux.Periodic.B q hom))
    x y u q hy hit
  have hcut (N : ℕ) : slabAction G emb hc q (u N) =
      normalizedTowerBudget g T N :=
    tower_slabAction_eq q hom g N emb hc (u N) (read N)
  have href : slabAction G emb hc q y =
      graphAction G (!hom) B hν q x T := by
    rw [slabAction_integral]
    unfold graphAction
    rw [Measure.restrict_congr_set (μ:=volume)
      (Ioo_ae_eq_Icc (a:=0) (b:=T))]
    apply lintegral_congr_ae
    filter_upwards [reached_middle_eq q hom hν x hT z hi sol] with t ht
    unfold GraphData.mid
    rw [show GraphData.solve G (!hom) hT hν y=z from
      solve_slabData q hom hT hν z]
    change ENNReal.ofReal (‖midQ (CriticalEndpoint.mid G z t)‖^4/ν^3) = _
    rw [ht]
  simpa only [hcut,href] using hconv

end Reached

section FixedLaw
variable {ν : ℝ} (hν : 0 < ν)
variable {S : Type*}
variable (datum : S → H G) (coeff : S → ModifiedNSE.Coeff (q+2))
variable (tower : ∀ a : S, ModifiedNSE.PeriodicGalerkinTower ν (coeff a))

def budgets (n N : ℕ) (a : S) : ℝ≥0∞ :=
  normalizedTowerBudget (tower a) (horizon n) N

/-- The original physical tower budget supplies the local continuation
transfer; no global weak Galerkin limit is needed. -/
theorem periodic_local_transfer
    (initial : ∀ a k, modeRead q hom s k (datum a)=vec (coeff a) k.val) :
    LocalActionTransfer G (!hom) B hν q datum (budgets q coeff tower) := by
  intro a n T hTN reach
  have conv := periodic_local_action_tendsto q hom hν
    (tower a) (datum a) (initial a) reach
  rw [← conv.liminf_eq]
  rw [liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat]
  apply iSup_mono
  intro i
  apply iInf_mono
  intro j
  apply iInf_mono
  intro _
  exact lintegral_mono_set (Icc_subset_Icc_right hTN)

variable [MeasurableSpace S]

/-- At fixed viscosity, the remaining nonlinear probability hypothesis
gives almost-sure global native graph reach. This is not yet a physical
LH path or an unconditional fixed-law estimate. -/
theorem O6_PERIODIC_GRAPH_REACH_OF_TIGHTNESS
    (μ : Measure S) [IsProbabilityMeasure μ]
    (initial : ∀ a k, modeRead q hom s k (datum a)=vec (coeff a) k.val)
    (tight : ∀ n, CofinalTight μ (budgets q coeff tower n)) :
    ∀ᵐ a ∂μ, ∀ T, 0<T → Reaches G (!hom) B hν (datum a) T := by
  have hb : ∀ᵐ a ∂μ, ∀ n, CofinalBound (budgets q coeff tower n) a :=
    ae_all_iff.mpr (fun n => ae_cofinalBound_of_cofinalTight μ _ (tight n))
  filter_upwards [hb] with a ha
  exact reaches_of_cofinal_local_action G (!hom) B hν q datum (budgets q coeff tower)
    (periodic_embeddings q hom hν) (periodic_cancel q hom)
    (periodic_local_transfer q hom hν datum coeff tower initial) a ha

/-- Physical receiver: only the original-trace global graph readout and
the genuinely nonlinear fixed-law probability estimate remain inputs
in addition to the actual tower and its initial encoding. -/
theorem O6_PERIODIC_PREFIX_OF_TOWER_TIGHTNESS
    (μ : Measure S) [IsProbabilityMeasure μ]
    (physicalDatum : S → D3_QFB.EnergyPath.Field M)
    (initial : ∀ a k, modeRead q hom s k (datum a)=vec (coeff a) k.val)
    (readout : ∀ a : S,
      (∀ T, 0<T → Reaches G (!hom) B hν (datum a) T) →
      ∃ p : D3_QFB.EnergyPath.LHPath M ν (physicalDatum a), ∀ n : ℕ,
        action M (torusSq (q+2) (q+1)) ν p.1 (Icc 0 (horizon n)) ≤
          graphAction G (!hom) B hν q (datum a) (horizon n))
    (tight : ∀ n, CofinalTight μ (budgets q coeff tower n)) :
    ∀ᵐ a ∂μ, ∃ p : D3_QFB.EnergyPath.LHPath M ν (physicalDatum a),
      ∀ n : ℕ, action M (torusSq (q+2) (q+1)) ν p.1
        (Icc 0 (horizon n)) < ⊤ := by
  have hb : ∀ᵐ a ∂μ, ∀ n, CofinalBound (budgets q coeff tower n) a :=
    ae_all_iff.mpr (fun n => ae_cofinalBound_of_cofinalTight μ _ (tight n))
  have hr := O6_PERIODIC_GRAPH_REACH_OF_TIGHTNESS q hom hν datum coeff tower μ
    initial tight
  have transfer := periodic_local_transfer q hom hν datum coeff tower initial
  filter_upwards [hb,hr] with a ha reach
  obtain ⟨p,hp⟩ := readout a reach
  refine ⟨p,?_⟩
  intro n
  have hn : 0<horizon n := by unfold horizon; positivity
  obtain ⟨k,hk⟩ := liminf_le_of_cofinalBound _ a (ha n)
  exact (hp n).trans_lt
    (((transfer a n _ le_rfl (reach _ hn)).trans hk).trans_lt
      (ENNReal.natCast_lt_top k))

end FixedLaw

#check @tower_midpoint_eq
#check @tower_slabAction_eq
#check @periodic_local_action_tendsto
#check @periodic_local_transfer
#check @O6_PERIODIC_GRAPH_REACH_OF_TIGHTNESS
#check @O6_PERIODIC_PREFIX_OF_TOWER_TIGHTNESS

end
end AttackOnStokes.Bridges.O6PeriodicActionClosure
