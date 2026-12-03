import Spine.Bridges.CriticalClassicalMomentum
import Spine.Bridges.CriticalJointVelocity
import Spine.Bridges.CriticalPressurePolynomial

namespace AttackOnStokes.Bridges.D4_CRITICAL
open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric CriticalLifetime
open CriticalVelocityIntegrability Mejor.Fourierman
open scoped ENNReal Interval Topology ContDiff InnerProductSpace ComplexConjugate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 850000

/-- Smooth physical velocity and pressure on the open positive-time region and
the real, unforced, incompressible pointwise equation of this same pair. -/
def Classical {d : ℕ} (ν : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → Velocity d)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) (Ioi 0 ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => p z.1 z.2) (Ioi 0 ×ˢ univ) ∧
  ∀ t, 0<t → CriticalClassicalMomentum.EquationAt ν u (p t) t

/-- Critical small-data extension on ℝ^(n+2), with finite-energy inhomogeneous
trace, the calibrated homogeneous threshold and the global quartic action bound
of exactly the velocity synthesized in the classical conclusion. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0<ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν) :
    let M := SpatialFlux.Euclidean.m n
    let B := SpatialFlux.Euclidean.B n
    let f := fun t => CriticalTracePressure.Euclidean.profile n (velocity M true B hν a t)
    let u := fun t => fouriermanSynthesis volume id (f t)
    let p := fun t => fouriermanSynthesis volume id (CriticalTracePressure.modes volume (SpatialFlux.Euclidean.k n) (f t))
    CriticalGlobal.Conclusion M true B n hν a (CriticalDomainBudget.euclideanD n) ∧ Classical ν u p := by
  dsimp only
  refine ⟨CriticalGlobal.euclidean n hν a small,?_,?_,CriticalClassicalMomentum.euclidean n hν a small⟩
  · exact CriticalJointVelocity.euclidean n hν a small
  · exact CriticalJointSynthesis.positive volume id continuous_id _ (fun hd hlt =>
      CriticalPressurePolynomial.Euclidean.canonical n hν a small hd hlt)

/-- Critical small-data extension on the mean-zero unit torus in dimension n+2,
using count measure on integer Fourier modes and the physical 2π normalization.
The classical lift is invariant under every integer translation. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0<ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν) :
    let M := SpatialFlux.Periodic.m n false
    let B := SpatialFlux.Periodic.B n false
    let f := fun t => CriticalTracePressure.Periodic.profile n (velocity M true B hν a t)
    let u := fun t => fouriermanSynthesis Measure.count latticeFrequency (f t)
    let p := fun t => fouriermanSynthesis Measure.count latticeFrequency (CriticalTracePressure.modes Measure.count (SpatialFlux.Periodic.k n) (f t))
    CriticalGlobal.Conclusion M true B n hν a (CriticalDomainBudget.periodicD n) ∧ Classical ν u p ∧
      ∀ t x k, u t (x + latticeFrequency k) = u t x ∧ p t (x + latticeFrequency k) = p t x := by
  dsimp only
  have hc : Continuous (latticeFrequency (d := n+2)) := continuous_of_discreteTopology
  refine ⟨CriticalGlobal.periodic n hν a small,⟨?_,?_,CriticalClassicalMomentum.periodic n hν a small⟩,?_⟩
  · exact CriticalJointVelocity.periodic n hν a small
  · exact CriticalJointSynthesis.positive Measure.count latticeFrequency hc _ (fun hd hlt =>
      CriticalPressurePolynomial.Periodic.canonical n hν a small hd hlt)
  · intro t x k
    exact ⟨CriticalClassicalMomentum.lattice_periodic _ x k,CriticalClassicalMomentum.lattice_periodic _ x k⟩

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.D4_CRITICAL
