import Spine.Bridges.CriticalClassicalSolution
import Spine.Bridges.CriticalMaximalTrace

namespace AttackOnStokes.Bridges.D4_CRITICAL
open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric CriticalLifetime
open Mejor.Fourierman CriticalVelocityIntegrability
open scoped ENNReal Interval Topology ContDiff InnerProductSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 900000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)
  (B : H M →L[ℝ] H M →L[ℝ] H M) (n : ℕ) {ν : ℝ} (hν : 0<ν)

/-- A unique maximal trace, with a value precisely at times reached by the
actual critical graph of the datum. The datum is not required to be small. -/
def UniqueTrace (a : H M) : Prop :=
  ∃! q : ℝ → Option (H M), CriticalMaximalTrace.maximal M b B hν a q ∧
    CriticalMaximalTrace.criticalPath M b B hν a q

private theorem trace_identity {C : ℝ} {a : H M} (global : CriticalGlobal.Conclusion M b B n hν a C)
    (q : ℝ → Option (H M)) (hq : CriticalMaximalTrace.maximal M b B hν a q) (t : ℝ) (ht : 0 ≤ t) :
    q t = some (velocity M b B hν a t) := by
  have hS : 0 < t+1 := by linarith
  obtain ⟨x,hT,ha,hx,he,_⟩ := global.1 (t+1) hS
  have hmem : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
  rw [hq (t+1) hT x ha hx t hmem,he hmem]

/-- Global graph, sharp-margin homogeneous action, smooth classical velocity
and pressure away from the initial trace, and closed-time smoothness for
all-order data. Each assertion uses the same canonical solution. -/
def Extension (C : ℝ) (a : H M) (u : ℝ → EuclideanSpace ℝ (Fin d) → Velocity d)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  CriticalGlobal.Conclusion M b B n hν a C ∧ Classical ν u p ∧
    (∀ q : ℝ → Option (H M), CriticalMaximalTrace.maximal M b B hν a q →
      ∀ t, 0 ≤ t → q t = some (velocity M b B hν a t)) ∧
    (CriticalInitialSmooth.SmoothData (physical M b) a →
      ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) (Ici 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => p z.1 z.2) (Ici 0 ×ˢ univ))

/-- The registered whole-space endpoint in dimension d=n+2 and Sobolev order
s=n/2, for finite-energy real solenoidal data. Lebesgue frequency measure and
wavevector 2πξ fix the normalization of the calibrated constant. -/
theorem registered_euclidean (n : ℕ) {ν : ℝ} (hν : 0<ν) :
    let M := CriticalEuclidean.M n
    let B := SpatialFlux.Euclidean.B n
    let W := physical M true
    let D := CriticalDomainBudget.euclideanD n
    (∀ v : H M, |⟪Q W n (CriticalEuclidean.adv n v), Q W n v⟫_ℝ| ≤
      D * ‖Q W n (J M v)‖ * ‖G M true (Q W n v)‖^2) ∧
    Dense {a : H M | CriticalInitialSmooth.SmoothData W a} ∧
    (∀ a : H M, UniqueTrace M true B hν a) ∧
    ∀ a : H M, D * ‖Q W n a‖ < ν →
      let f := fun t => CriticalTracePressure.Euclidean.profile n (velocity M true B hν a t)
      let u := fun t => fouriermanSynthesis volume id (f t)
      let p := fun t => fouriermanSynthesis volume id (CriticalTracePressure.modes volume (SpatialFlux.Euclidean.k n) (f t))
      Extension M true B n hν D a u p := by
  dsimp only
  refine ⟨CriticalDomainBudget.euclidean_diagonal n,CriticalInitialSmooth.dense_smooth _,CriticalMaximalTrace.euclidean n hν,?_⟩
  intro a small
  obtain ⟨global,reg⟩ := euclidean n hν a small
  exact ⟨global,reg,trace_identity _ _ _ n hν global,euclidean_core n hν a small⟩

/-- The registered unit-torus endpoint in dimension d=n+2. The trace is in
the finite-energy, real, mean-zero solenoidal Hilbert chart. Counting measure
and wavevector 2πk fix the constant. Both synthesized fields descend to the torus. -/
theorem registered_periodic (n : ℕ) {ν : ℝ} (hν : 0<ν) :
    let M := CriticalPeriodic.M n false
    let B := SpatialFlux.Periodic.B n false
    let W := physical M true
    let D := CriticalDomainBudget.periodicD n
    (∀ v : H M, |⟪Q W n (CriticalPeriodic.adv n false v), Q W n v⟫_ℝ| ≤
      D * ‖Q W n (J M v)‖ * ‖G M true (Q W n v)‖^2) ∧
    Dense {a : H M | CriticalInitialSmooth.SmoothData W a} ∧
    (∀ a : H M, UniqueTrace M true B hν a) ∧
    ∀ a : H M, D * ‖Q W n a‖ < ν →
      let f := fun t => CriticalTracePressure.Periodic.profile n (velocity M true B hν a t)
      let pHat := fun t => CriticalTracePressure.modes Measure.count (SpatialFlux.Periodic.k n) (f t)
      let u := fun t => fouriermanSynthesis Measure.count latticeFrequency (f t)
      let p := fun t => fouriermanSynthesis Measure.count latticeFrequency (pHat t)
      Extension M true B n hν D a u p ∧
        (∀ t, f t 0 = 0 ∧ pHat t 0 = 0) ∧
        ∀ t x k, u t (x + latticeFrequency k) = u t x ∧ p t (x + latticeFrequency k) = p t x := by
  dsimp only
  refine ⟨CriticalDomainBudget.periodic_diagonal n false,CriticalInitialSmooth.dense_smooth _,CriticalMaximalTrace.periodic n false hν,?_⟩
  intro a small
  obtain ⟨global,reg,per⟩ := periodic n hν a small
  refine ⟨⟨global,reg,trace_identity _ _ _ n hν global,periodic_core n hν a small⟩,?_,per⟩
  intro t
  have hk : SpatialFlux.Periodic.k n 0 = 0 := by ext i; simp [SpatialFlux.Periodic.k,FluxEnergy.wave]
  simp [CriticalTracePressure.Periodic.profile,CriticalSpatialSynthesis.periodicCoefficients,
    CriticalTracePressure.modes,hk,CriticalPressure.zero_mode]

#print axioms registered_euclidean
#print axioms registered_periodic
end
end AttackOnStokes.Bridges.D4_CRITICAL
