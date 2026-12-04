import Spine.Bridges.O6EuclideanWeakSpatial
import Spine.Bridges.O6PeriodicSpacetimeReadout

/-!
# O6: coherent Euclidean spatial witness

Reuse only the domain-independent L² representative construction
and half-line exhaustion from O6PeriodicSpacetimeReadout. The actual
Euclidean derivative readout is a continuous linear operator. Its
application to the canonical high field supplies coherent gradients
on all observation slabs, with no separate timewise derivative choice.

The physical initial trace, weak divergence, weak spatial gradient,
joint representatives and two-time energy identity are assembled in
the original Euclidean EnergyPath.Witness carrier. No mean-zero or
finite spatial measure assumption is imposed on the whole space.
The full weak momentum equation is the explicit remaining PDE input.
Cutoff realization and fixed-law nonlinear tightness remain open.

Source preparation; native elaboration has not been checked.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6EuclideanSpatialWitness

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology Interval InnerProductSpace BigOperators
open DimensionalGGHMMSM
open O6EuclideanEnergyReadout O6EuclideanDissipation O6EuclideanWeakSpatial
open O6PeriodicSpacetimeReadout (joint_rep_of_ae halfline_cover)
noncomputable section

variable (q : ℕ)
local notation "d" => (q+2)
local notation "X" => FourierTrace.Euclidean d
local notation "G" => FourierTrace.euclidean d
local notation "M" => D3_QFB.EnergyPath.euclidean d
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Euclidean.convection q

variable {ν : ℝ} (hν : 0<ν) (x : H G)

abbrev GlobalReach := ∀ T, 0<T → CriticalLifetime.Reaches G true B hν x T

/-- Single high field of the canonical reached trace. The inverse of J
is used only through its a.e. readout on each actual solved slab. -/
def highField (t : ℝ) : H G :=
  Function.invFun (J G) (CriticalLifetime.velocity G true B hν x t)

theorem highField_on_slab {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G true (-B) hT hν z) :
    highField q hν x =ᵐ[volume.restrict (Icc 0 T)] (z.val.2.1 : ℝ → H G) := by
  have tr := CriticalLifetime.velocity_eq G true B hν x
    (euclidean_embeddings q hν) hT z hi sol
  filter_upwards [StokesEvaluation.trace_ae (scale G) hT z,
    ae_restrict_mem measurableSet_Icc] with t he ht
  have hv : CriticalLifetime.velocity G true B hν x t=J G (z.val.2.1 t) :=
    (tr ht).symm.trans he
  unfold highField
  rw [hv,Function.leftInverse_invFun (StokesCausality.injective_embedding G)]

theorem highField_measurable (reach : GlobalReach q hν x) :
    AEStronglyMeasurable (highField q hν x) (volume.restrict (Ici 0)) := by
  rw [← halfline_cover,aestronglyMeasurable_iUnion_iff]
  intro n
  have hn : 0<horizon n := by unfold horizon; positivity
  obtain ⟨hT,z,hi,sol⟩ := reach (horizon n) hn
  exact (Lp.aestronglyMeasurable z.val.2.1).congr
    (highField_on_slab q hν x hT z hi sol).symm

theorem trace_continuous_halfline (reach : GlobalReach q hν x) :
    ContinuousOn (physicalTrace q hν x) (Ici 0) := by
  intro t ht
  have ht' : 0≤t := ht
  have hp : 0<t+1 := by linarith
  have h := trace_continuous q hν x (reach (t+1) hp)
    t ⟨ht',by linarith⟩
  apply h.mono_of_mem_nhdsWithin
  have hm : Iic (t+1) ∈ 𝓝[Ici (0:ℝ)] t :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith))
  exact (inter_mem self_mem_nhdsWithin hm).mono (fun z hz => ⟨hz.1,hz.2⟩)

theorem trace_measurable (reach : GlobalReach q hν x) :
    AEStronglyMeasurable (physicalTrace q hν x) (volume.restrict (Ici 0)) :=
  (trace_continuous_halfline q hν x reach).aestronglyMeasurable measurableSet_Ici

theorem trace_matches_high (reach : GlobalReach q hν x) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      Matches q s (J G (highField q hν x t)) (physicalTrace q hν x t) := by
  rw [← halfline_cover,ae_restrict_iUnion_iff]
  intro n
  have hn : 0<horizon n := by unfold horizon; positivity
  obtain ⟨hT,z,hi,sol⟩ := reach (horizon n) hn
  filter_upwards [highField_on_slab q hν x hT z hi sol,
    StokesEvaluation.trace_ae (scale G) hT z,
    ae_restrict_mem measurableSet_Icc] with t hh he ht
  rw [hh,trace_on_slab q hν x hT z hi sol ht,he]
  exact decode_matches q s (by positivity) _

/-- The directional gradient is the continuous physical derivative
readout of the very same high-order field. -/
def gradPath (i : Fin d) (t : ℝ) : E :=
  derivativeRead q i (highField q hν x t)

theorem gradPath_measurable (reach : GlobalReach q hν x) (i : Fin d) :
    AEStronglyMeasurable (gradPath q hν x i) (volume.restrict (Ici 0)) :=
  (derivativeRead q i).continuous.comp_aestronglyMeasurable
    (highField_measurable q hν x reach)

theorem trace_joint_rep (reach : GlobalReach q hν x) :
    ∃ raw : ℝ → X → X,
      AEStronglyMeasurable (Function.uncurry raw)
        ((volume.restrict (Ici 0)).prod M.μ) ∧
      ∀ t, (fun y => physicalTrace q hν x t y)=ᵐ[M.μ] raw t :=
  joint_rep_of_ae M.μ (volume.restrict (Ici 0)) _
    (trace_measurable q hν x reach)

theorem grad_joint_rep (reach : GlobalReach q hν x) :
    ∃ grad : ℝ → Fin d → X → X,
      (∀ i,AEStronglyMeasurable (fun z : ℝ × X => grad z.1 i z.2)
        ((volume.restrict (Ici 0)).prod M.μ)) ∧
      ∀ i t, (fun y => gradPath q hν x i t y)=ᵐ[M.μ] grad t i := by
  classical
  choose g mg hg using fun i : Fin d =>
    joint_rep_of_ae M.μ (volume.restrict (Ici 0))
      (gradPath q hν x i) (gradPath_measurable q hν x reach i)
  exact ⟨fun t i y => g i t y,mg,hg⟩

/-- Physical L² norm calibration of the raw gradient representatives.
The spatial integrals are finite by actual L² membership, not because
the spatial domain has finite measure. -/
theorem gradient_norm_readout (w : Fin d → E) (g : Fin d → X → X)
    (rep : ∀ i, (fun y => w i y)=ᵐ[M.μ] g i) :
    (∫ y, ∑ i : Fin d, ‖g i y‖^2 ∂M.μ)=∑ i,‖w i‖^2 := by
  have eq : (fun y => ∑ i : Fin d,‖g i y‖^2)=ᵐ[M.μ]
      fun y => ∑ i : Fin d,‖w i y‖^2 := by
    filter_upwards [ae_all_iff.mpr rep] with y hy
    exact Finset.sum_congr rfl (fun i _ => by rw [← hy i])
  rw [integral_congr_ae eq,integral_finsetSum Finset.univ
    (fun i _ => (Lp.memLp (w i)).integrable_norm_pow (p:=2) (by decide))]
  apply Finset.sum_congr rfl
  intro i _
  have h := L2.inner_def (𝕜:=ℝ) (w i) (w i)
  simpa only [real_inner_self_eq_norm_sq] using h.symm

theorem gradient_congr_raw (u : E) (w : Fin d → E)
    (raw : X → X) (grad : Fin d → X → X)
    (hu : (fun y => u y)=ᵐ[M.μ] raw)
    (hw : ∀ i, (fun y => w i y)=ᵐ[M.μ] grad i)
    (weak : D3_QFB.EnergyPath.weakGradient M (fun y => u y) (fun i y => w i y)) :
    D3_QFB.EnergyPath.weakGradient M raw grad := by
  intro i φ hφ
  have hL : (∫ y,⟪grad i y,φ y⟫_ℝ ∂M.μ)=
      ∫ y,⟪w i y,φ y⟫_ℝ ∂M.μ := by
    apply integral_congr_ae
    filter_upwards [hw i] with y hy
    rw [← hy]
  have hR : (∫ y,⟪raw y,D3_QFB.EnergyPath.dx M φ i y⟫_ℝ ∂M.μ)=
      ∫ y,⟪u y,D3_QFB.EnergyPath.dx M φ i y⟫_ℝ ∂M.μ := by
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [← hy]
  rw [hL,hR]
  exact weak i φ hφ

/-- Two-time identity on all reached horizons, with actual extended
physical first-derivative charge known finite almost everywhere on
each compact slab. -/
theorem energy_between (a : E) (ha : Matches q s x a)
    (reach : GlobalReach q hν x) {r t : ℝ} (hr : 0≤r) (hrt : r≤t) :
    ‖physicalTrace q hν x t‖^2+
      2*ν*(∫ z in Icc r t,(wholeSq d 2 (physicalTrace q hν x z)).toReal)=
      ‖physicalTrace q hν x r‖^2 := by
  let D := fun z => (wholeSq d 2 (physicalTrace q hν x z)).toReal
  have ht0 : 0≤t := hr.trans hrt
  have hT : 0<t+1 := by linarith
  obtain ⟨_,hi,bal⟩ := reached_kinetic_balance q hν x a ha (reach (t+1) hT)
  have hrT : r∈Icc (0:ℝ) (t+1) := ⟨hr,by linarith⟩
  have htT : t∈Icc (0:ℝ) (t+1) := ⟨ht0,by linarith⟩
  have h0r : IntervalIntegrable D volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr
      (hi.mono_set (Icc_subset_Icc_right hrT.2))
  have hrt' : IntervalIntegrable D volume r t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hrt).mpr
      (hi.mono_set (Icc_subset_Icc hr htT.2))
  have eq := intervalIntegral.integral_add_adjacent_intervals h0r hrt'
  rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hrt,
    intervalIntegral.integral_of_le ht0,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at eq
  have er := bal r hrT
  have et := bal t htT
  change ‖physicalTrace q hν x r‖^2+2*ν*(∫ z in Icc 0 r,D z)=‖a‖^2 at er
  change ‖physicalTrace q hν x t‖^2+2*ν*(∫ z in Icc 0 t,D z)=‖a‖^2 at et
  change ‖physicalTrace q hν x t‖^2+2*ν*(∫ z in Icc r t,D z)=_
  linarith only [er,et,congrArg (fun z : ℝ => 2*ν*z) eq]

/-- Every spatial, temporal representative and energy field of the
actual Euclidean witness. The weak equation is intentionally not
included in the inputs of the construction of this package. -/
structure SpatialReadout (a : E) where
  raw : ℝ → X → X
  grad : ℝ → Fin d → X → X
  rawRep : ∀ t, (fun y => physicalTrace q hν x t y)=ᵐ[M.μ] raw t
  gradRep : ∀ i t, (fun y => gradPath q hν x i t y)=ᵐ[M.μ] grad t i
  rawMeas : AEStronglyMeasurable (Function.uncurry raw)
    ((volume.restrict (Ici 0)).prod M.μ)
  gradMeas : ∀ i,AEStronglyMeasurable (fun z : ℝ × X => grad z.1 i z.2)
    ((volume.restrict (Ici 0)).prod M.μ)
  gradient : ∀ᵐ t ∂volume.restrict (Ici 0),
    (∀ i,MemLp (grad t i) 2 M.μ) ∧ D3_QFB.EnergyPath.weakGradient M (raw t) (grad t)
  divFree : ∀ t,0≤t → D3_QFB.EnergyPath.weakDiv M (raw t)
  finiteDissipation : ∀ t,0≤t →
    IntegrableOn (D3_QFB.EnergyPath.dissip M grad) (Icc 0 t)
  continuous : ContinuousOn (physicalTrace q hν x) (Ici 0)
  initial : physicalTrace q hν x 0=a
  balance : ∀ r t : ℝ,0≤r → r≤t →
    ‖physicalTrace q hν x t‖^2+
      2*ν*(∫ z in Icc r t,D3_QFB.EnergyPath.dissip M grad z)=
      ‖physicalTrace q hν x r‖^2

theorem spatialReadout_exists (a : E) (ha : Matches q s x a)
    (reach : GlobalReach q hν x) :
    Nonempty (SpatialReadout q hν x a) := by
  obtain ⟨raw,mraw,hraw⟩ := trace_joint_rep q hν x reach
  obtain ⟨grad,mgrad,hgrad⟩ := grad_joint_rep q hν x reach
  let D := fun t => (wholeSq d 2 (physicalTrace q hν x t)).toReal
  have hd : D3_QFB.EnergyPath.dissip M grad =ᵐ[volume.restrict (Ici 0)] D := by
    filter_upwards [trace_matches_high q hν x reach] with t ht
    change (∫ y,∑ i : Fin d,‖grad t i y‖^2 ∂M.μ)=D t
    rw [gradient_norm_readout q (fun i => gradPath q hν x i t) (grad t)
      (fun i => hgrad i t)]
    dsimp only [D,gradPath]
    rw [derivativeRead_energy q,gradient_charge_eq q _ _ ht,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have fi (t : ℝ) (ht : 0≤t) :
      IntegrableOn (D3_QFB.EnergyPath.dissip M grad) (Icc 0 t) := by
    have hT : 0<t+1 := by linarith
    obtain ⟨_,hI,_⟩ := reached_kinetic_balance q hν x a ha (reach (t+1) hT)
    exact (hI.mono_set (Icc_subset_Icc_right (by linarith))).congr
      (hd.filter_mono (ae_mono (Measure.restrict_mono
        (show Icc (0:ℝ) t⊆Ici 0 from fun _ h => h.1) le_rfl))).symm
  refine ⟨{raw:=raw,grad:=grad,rawRep:=hraw,gradRep:=hgrad,
    rawMeas:=mraw,gradMeas:=mgrad,gradient:=?_,divFree:=?_,
    finiteDissipation:=fi,continuous:=trace_continuous_halfline q hν x reach,
    initial:=trace_initial q hν x a ha (reach 1 zero_lt_one),balance:=?_}⟩
  · filter_upwards [trace_matches_high q hν x reach] with t ht
    refine ⟨fun i => (Lp.memLp (gradPath q hν x i t)).congr (hgrad i t),?_⟩
    exact gradient_congr_raw q (physicalTrace q hν x t)
      (fun i => gradPath q hν x i t) (raw t) (grad t)
      (hraw t) (fun i => hgrad i t)
      (matched_weakGradient q (highField q hν x t) _ ht)
  · intro t ht φ hφ
    have weak := matched_weakDiv q s
      (CriticalLifetime.velocity G true B hν x t) (physicalTrace q hν x t)
      (decode_matches q s (by positivity) _) φ hφ
    have eq : (∫ y,∑ i,raw t y i*D3_QFB.EnergyPath.dx M φ i y ∂M.μ)=
        ∫ y,∑ i,physicalTrace q hν x t y i*D3_QFB.EnergyPath.dx M φ i y ∂M.μ := by
      apply integral_congr_ae
      filter_upwards [hraw t] with y hy
      rw [← hy]
    exact eq.trans weak
  · intro r t hr hrt
    have eq := integral_congr_ae (hd.filter_mono
      (ae_mono (Measure.restrict_mono (show Icc r t⊆Ici 0 from
        fun _ h => hr.trans h.1) le_rfl)))
    rw [eq]
    exact energy_between q hν x a ha reach hr hrt

/-- Only the physical momentum equation is still required. The
Euclidean model has zeroMean=false, so the torus mean constraint
does not impose an unjustified L¹ condition on a whole-space field. -/
def SpatialReadout.toWitness {a : E} (R : SpatialReadout q hν x a)
    (momentum : D3_QFB.EnergyPath.weakEquation M ν a R.raw R.grad) :
    D3_QFB.EnergyPath.Witness M ν a (physicalTrace q hν x) where
  raw := R.raw
  grad := R.grad
  represents := fun t _ => R.rawRep t
  measurableRaw := R.rawMeas
  measurableGrad := R.gradMeas
  gradient := R.gradient
  divFree := R.divFree
  mean := by
    intro h
    change false=true at h
    cases h
  finiteDissipation := R.finiteDissipation
  weakContinuous := fun v => R.continuous.inner continuousOn_const
  initial := R.initial
  initialLimit := by
    have h := R.continuous (0:ℝ) (show (0:ℝ) ∈ Ici 0 from le_rfl)
    change Tendsto (physicalTrace q hν x) (𝓝[≥] 0)
      (𝓝 (physicalTrace q hν x 0)) at h
    rw [R.initial] at h
    exact h
  equation := momentum
  energy := fun t ht => by
    have h := R.balance 0 t le_rfl ht
    rw [R.initial] at h
    exact h.le
  laterEnergy := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    intro t hrt
    exact (R.balance r t hr hrt).le

#check @trace_matches_high
#check @grad_joint_rep
#check @energy_between
#check @spatialReadout_exists
#check @SpatialReadout.toWitness

end
end AttackOnStokes.Bridges.O6EuclideanSpatialWitness
