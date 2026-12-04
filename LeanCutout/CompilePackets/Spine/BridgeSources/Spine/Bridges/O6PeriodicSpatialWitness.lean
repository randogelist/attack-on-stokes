import Spine.Bridges.O6PeriodicSpacetimeReadout

/-!
# O6: coherent spatial witness for the canonical periodic trace

The derivative classes constructed previously are unique by physical
Parseval. Their difference is the derivative class of the difference
of the high coordinates. The kinetic multiplier therefore bounds
their Lipschitz constants. Applying the existing joint representative
construction to these continuous readouts removes arbitrary timewise
selection of weak gradients.

All fields of the actual EnergyPath.Witness except the full spacetime
momentum equation are assembled for a globally reached canonical
homogeneous graph. The original trace is retained, and the kinetic
energy balance is an equality at every pair of nonnegative times.
The remaining momentum equation is an explicit input to the final
witness constructor, not a consequence of the energy identity.

Candidate source; no native compilation or fixed-law closure asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicSpatialWitness

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology Interval InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O6PeriodicEnergyReadout O6PeriodicDissipation O6PeriodicWeakSpatial
open O6PeriodicSpacetimeReadout O6PeriodicActionClosure
noncomputable section

variable (q : ℕ)
local notation "G" => FourierTrace.periodic (q+2) true
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "s" => ((q:ℝ)/2)
local notation "B" => CriticalDuhamel.Periodic.convection q true
local notation "K" => CriticalMetric.Q (CriticalMetric.kinetic G) q
local notation "Torus" => UnitAddTorus (Fin (q+2))

/-- The physical field represented by the native high coordinate. -/
def highVelocity (x : H G) : E :=
  decodeL2 q s (by positivity) (J G x)

theorem highVelocity_matches (x : H G) :
    Matches q s (J G x) (highVelocity q x) :=
  decodeL2_matches q s (by positivity) _

theorem highVelocity_sub (x y : H G) :
    highVelocity q (x-y)=highVelocity q x-highVelocity q y := by
  apply matches_unique q s
  · exact highVelocity_matches q (x-y)
  · rw [map_sub]
    exact matches_sub q s (highVelocity_matches q x) (highVelocity_matches q y)

/-- Choose once from the unique physical derivative classes of each high
coordinate, not from arbitrary time-dependent weak-gradient witnesses. -/
def derivativeRead (x : H G) : Fin (q+2) → E :=
  (gradient_classes q x (highVelocity q x) (highVelocity_matches q x)).choose

theorem derivativeRead_coeff (x : H G) (i : Fin (q+2))
    (k : ModifiedNSE.Mode (q+2)) :
    torusFourier (q+2) (derivativeRead q x i) k =
      derivativeSymbol q i k • torusFourier (q+2) (highVelocity q x) k :=
  (gradient_classes q x (highVelocity q x)
    (highVelocity_matches q x)).choose_spec.1 i k

theorem derivativeRead_energy (x : H G) :
    (∑ i, ‖derivativeRead q x i‖^2)=‖K x‖^2 :=
  (gradient_classes q x (highVelocity q x)
    (highVelocity_matches q x)).choose_spec.2

theorem derivativeRead_sub (x y : H G) (i : Fin (q+2)) :
    derivativeRead q (x-y) i=derivativeRead q x i-derivativeRead q y i := by
  apply fourier_injective q
  intro k
  rw [derivativeRead_coeff q (x-y) i k,highVelocity_sub q,
    fourier_sub q,fourier_sub q,derivativeRead_coeff q x i k,
    derivativeRead_coeff q y i k,smul_sub]

theorem derivativeRead_norm (x : H G) (i : Fin (q+2)) :
    ‖derivativeRead q x i‖ ≤ ‖K x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← derivativeRead_energy q x]
  exact Finset.single_le_sum (s:=Finset.univ)
    (fun j _ => sq_nonneg ‖derivativeRead q x j‖) (Finset.mem_univ i)

/-- The physical derivative is a continuous readout of the actual
high coordinate. The proof uses differences, not a measurable-choice
assertion about an arbitrary set of weak gradients. -/
theorem derivativeRead_lipschitz (i : Fin (q+2)) :
    LipschitzWith ‖K‖₊ (fun x : H G => derivativeRead q x i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← derivativeRead_sub q x y i]
  exact (derivativeRead_norm q (x-y) i).trans (K.le_opNorm (x-y))

theorem derivativeRead_weak (x : H G) :
    weakGradient M (fun y => highVelocity q x y)
      (fun i y => derivativeRead q x i y) := by
  apply weakGradient_of_modes (q+2)
  exact derivativeRead_coeff q x

section Global

variable {ν : ℝ} (hν : 0 < ν) (x : H G)

abbrev GlobalReach := ∀ T, 0<T → CriticalLifetime.Reaches G false B hν x T

/-- One high-coordinate derivative path for each physical direction. -/
def gradPath (i : Fin (q+2)) (t : ℝ) : E :=
  derivativeRead q (highField q hν x t) i

theorem gradPath_measurable (reach : GlobalReach q hν x) (i : Fin (q+2)) :
    AEStronglyMeasurable (gradPath q hν x i) (volume.restrict (Ici 0)) :=
  (derivativeRead_lipschitz q i).continuous.comp_aestronglyMeasurable
    (highField_measurable q hν x reach)

theorem gradPath_joint_rep (reach : GlobalReach q hν x) :
    ∃ grad : ℝ → Fin (q+2) → Torus → Vec (q+2),
      (∀ i, AEStronglyMeasurable (fun z : ℝ × Torus => grad z.1 i z.2)
        ((volume.restrict (Ici 0)).prod M.μ)) ∧
      ∀ i t, (fun y => gradPath q hν x i t y) =ᵐ[M.μ] grad t i := by
  classical
  choose g mg hg using fun i : Fin (q+2) =>
    joint_rep_of_ae M.μ (volume.restrict (Ici 0))
      (gradPath q hν x i) (gradPath_measurable q hν x reach i)
  exact ⟨fun t i y => g i t y,mg,hg⟩

/-- The actual canonical trace equals the decoded high coordinate
almost everywhere, not necessarily at exceptional graph times. -/
theorem highVelocity_eq_ae (reach : GlobalReach q hν x) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      highVelocity q (highField q hν x t)=physicalTrace q hν x t := by
  filter_upwards [physicalTrace_matches_high_ae q hν x reach] with t ht
  exact matches_unique q s (highVelocity_matches q _) ht

theorem trace_continuous_halfline (reach : GlobalReach q hν x) :
    ContinuousOn (physicalTrace q hν x) (Ici 0) := by
  intro t ht
  have hp : 0<t+1 := by have ht' : 0≤t := ht; linarith
  have h := physicalTrace_continuousOn_reached q hν x (reach (t+1) hp)
    t ⟨ht,by linarith⟩
  apply h.mono_of_mem_nhdsWithin
  have hm : Iic (t+1) ∈ 𝓝[Ici (0:ℝ)] t :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith))
  exact (inter_mem self_mem_nhdsWithin hm).mono (fun z hz => ⟨hz.1,hz.2⟩)

/-- Congruence of the weak-gradient test under replacement of all
spatial representatives by equal physical L² classes. -/
theorem gradient_congr_raw (u : E) (w : Fin (q+2) → E)
    (raw : Torus → Vec (q+2)) (grad : Fin (q+2) → Torus → Vec (q+2))
    (hu : (fun y => u y) =ᵐ[M.μ] raw)
    (hw : ∀ i, (fun y => w i y) =ᵐ[M.μ] grad i)
    (weak : weakGradient M (fun y => u y) (fun i y => w i y)) :
    weakGradient M raw grad := by
  intro i φ hφ
  have hL : (∫ y, ⟪grad i y,φ y⟫_ℝ ∂M.μ) =
      ∫ y, ⟪w i y,φ y⟫_ℝ ∂M.μ := by
    apply integral_congr_ae
    filter_upwards [hw i] with y hy
    rw [← hy]
  have hR : (∫ y, ⟪raw y,dx M φ i y⟫_ℝ ∂M.μ) =
      ∫ y, ⟪u y,dx M φ i y⟫_ℝ ∂M.μ := by
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [← hy]
  rw [hL,hR]
  exact weak i φ hφ

/-- The exact spatial witness data for the physical half-line. The
only missing field of EnergyPath.Witness is the momentum equation.
The additional representative equalities identify the data used
in that future equation with the already constructed readouts. -/
structure SpatialReadout (a : E) where
  raw : ℝ → Torus → Vec (q+2)
  grad : ℝ → Fin (q+2) → Torus → Vec (q+2)
  rawRep : ∀ t, (fun y => physicalTrace q hν x t y) =ᵐ[M.μ] raw t
  gradRep : ∀ i t, (fun y => gradPath q hν x i t y) =ᵐ[M.μ] grad t i
  rawMeas : AEStronglyMeasurable (Function.uncurry raw)
    ((volume.restrict (Ici 0)).prod M.μ)
  gradMeas : ∀ i, AEStronglyMeasurable (fun z : ℝ × Torus => grad z.1 i z.2)
    ((volume.restrict (Ici 0)).prod M.μ)
  gradient : ∀ᵐ t ∂volume.restrict (Ici 0),
    (∀ i, MemLp (grad t i) 2 M.μ) ∧ weakGradient M (raw t) (grad t)
  divFree : ∀ t, 0≤t → weakDiv M (raw t)
  mean : ∀ t, 0≤t → (∫ y, raw t y ∂M.μ)=0
  finiteDissipation : ∀ t, 0≤t → IntegrableOn (dissip M grad) (Icc 0 t)
  continuous : ContinuousOn (physicalTrace q hν x) (Ici 0)
  initial : physicalTrace q hν x 0=a
  balance : ∀ r t : ℝ, 0≤r → r≤t →
    ‖physicalTrace q hν x t‖^2+2*ν*(∫ z in Icc r t,dissip M grad z)=
      ‖physicalTrace q hν x r‖^2

/-- All the spatial, measurability and energy fields are supplied by
the globally reached graph and the exact initial physical encoding. -/
theorem spatialReadout_exists (a : E) (ha : Matches q s x a)
    (reach : GlobalReach q hν x) :
    Nonempty (SpatialReadout q hν x a) := by
  obtain ⟨raw,mraw,hraw⟩ := physicalTrace_joint_rep q hν x reach
  obtain ⟨grad,mgrad,hgrad⟩ := gradPath_joint_rep q hν x reach
  have hd : ∀ᵐ t ∂volume.restrict (Ici 0),
      dissip M grad t=(torusSq (q+2) 2 (physicalTrace q hν x t)).toReal := by
    filter_upwards [physicalTrace_matches_high_ae q hν x reach] with t ht
    have H := O2PeriodicKineticCalibration.gradient_norm_readout
      (fun i => gradPath q hν x i t) (grad t) (fun i => hgrad i t)
    change (∑ i, ‖gradPath q hν x i t‖^2)=dissip M grad t at H
    rw [← H,gradient_charge_eq q ht]
    change (∑ i, ‖derivativeRead q (highField q hν x t) i‖^2)=_
    rw [derivativeRead_energy q,ENNReal.toReal_ofReal (sq_nonneg _)]
  have fi (t : ℝ) (ht : 0≤t) : IntegrableOn (dissip M grad) (Icc 0 t) := by
    have hT : 0<t+1 := by linarith
    obtain ⟨_,hI,_⟩ := reached_kinetic_balance q hν x a ha (reach (t+1) hT)
    exact (hI.mono_set (Icc_subset_Icc_right (by linarith))).congr
      (hd.filter_mono (ae_mono (Measure.restrict_mono
        (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1) le_rfl))).symm
  refine ⟨{raw:=raw,grad:=grad,rawRep:=hraw,gradRep:=hgrad,
    rawMeas:=mraw,gradMeas:=mgrad,gradient:=?_,divFree:=?_,mean:=?_,
    finiteDissipation:=fi,continuous:=trace_continuous_halfline q hν x reach,
    initial:=physicalTrace_initial q hν x a ha (reach 1 zero_lt_one),
    balance:=?_}⟩
  · filter_upwards [highVelocity_eq_ae q hν x reach] with t ht
    refine ⟨fun i => (Lp.memLp (gradPath q hν x i t)).congr (hgrad i t),?_⟩
    apply gradient_congr_raw q (highVelocity q (highField q hν x t))
      (fun i => gradPath q hν x i t) (raw t) (grad t)
    · rw [ht]
      exact hraw t
    · exact fun i => hgrad i t
    · exact derivativeRead_weak q (highField q hν x t)
  · intro t ht φ hφ
    have weak := matching_weakDiv q s
      (CriticalLifetime.velocity G false B hν x t)
      (physicalTrace q hν x t) (decodeL2_matches q s (by positivity) _) φ hφ
    have eq : (∫ y, ∑ i, raw t y i * dx M φ i y ∂M.μ) =
        ∫ y, ∑ i, physicalTrace q hν x t y i * dx M φ i y ∂M.μ := by
      apply integral_congr_ae
      filter_upwards [hraw t] with y hy
      rw [← hy]
    exact eq.trans weak
  · intro t ht
    have eq : (∫ y, raw t y ∂M.μ)=∫ y, physicalTrace q hν x t y ∂M.μ :=
      integral_congr_ae (hraw t).symm
    rw [eq]
    exact matching_mean_zero q s (CriticalLifetime.velocity G false B hν x t)
      (physicalTrace q hν x t) (decodeL2_matches q s (by positivity) _)
  · intro r t hr hrt
    have eq := integral_congr_ae (hd.filter_mono
      (ae_mono (Measure.restrict_mono (show Icc r t ⊆ Ici 0 from
        fun _ h => hr.trans h.1) le_rfl)))
    rw [eq]
    exact physical_energy_between q hν x a ha reach hr hrt

/-- No further energy, gradient, measurability or initial-trace
assumption is needed to build the actual native witness.
The full physical weak momentum identity is the explicit remaining
input. -/
def SpatialReadout.toWitness {a : E} (R : SpatialReadout q hν x a)
    (momentum : weakEquation M ν a R.raw R.grad) :
    Witness M ν a (physicalTrace q hν x) where
  raw := R.raw
  grad := R.grad
  represents := fun t _ => R.rawRep t
  measurableRaw := R.rawMeas
  measurableGrad := R.gradMeas
  gradient := R.gradient
  divFree := R.divFree
  mean := fun _ => R.mean
  finiteDissipation := R.finiteDissipation
  weakContinuous := fun v => R.continuous.inner continuousOn_const
  initial := R.initial
  initialLimit := by
    have h := R.continuous (0:ℝ) (by exact le_rfl)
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

end Global

#check @derivativeRead_lipschitz
#check @gradPath_joint_rep
#check @spatialReadout_exists
#check @SpatialReadout.toWitness

end
end AttackOnStokes.Bridges.O6PeriodicSpatialWitness
