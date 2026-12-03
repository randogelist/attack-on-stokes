import Spine.Bridges.CriticalJointSynthesis
import Spine.Bridges.CriticalCanonicalTimeSmooth

namespace AttackOnStokes.Bridges.CriticalJointVelocity

open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric CriticalLifetime CriticalEndpoint
open CriticalVelocityIntegrability Mejor.Fourierman
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

/-- The actual global small-data whole-space velocity is jointly smooth at every
positive spacetime point in all registered dimensions. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (n+2)) => fouriermanSynthesis volume id
      (coefficients _ ((n:ℝ)/2) (velocity _ true (SpatialFlux.Euclidean.B n) hν a z.1)) z.2)
      (Ioi 0 ×ˢ univ) :=
  CriticalJointSynthesis.positive _ _ continuous_id _ (fun hd hlt =>
    CriticalCanonicalTimeSmooth.euclidean n hν a small hd hlt)

/-- The same joint regularity holds on the real cover of the unit torus for its
canonical mean-zero critical velocity. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (n+2)) => fouriermanSynthesis Measure.count latticeFrequency
      (CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a z.1)) z.2)
      (Ioi 0 ×ˢ univ) :=
  CriticalJointSynthesis.positive Measure.count latticeFrequency continuous_of_discreteTopology _ (fun hd hlt =>
    CriticalCanonicalTimeSmooth.periodic n hν a small hd hlt)

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalJointVelocity
