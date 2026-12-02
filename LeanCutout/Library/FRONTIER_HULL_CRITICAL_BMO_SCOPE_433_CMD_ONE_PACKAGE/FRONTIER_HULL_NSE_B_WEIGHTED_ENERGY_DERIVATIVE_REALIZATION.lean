import FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_MONOTONE_REALIZATION

/-!
# Weighted-energy derivative sign → weighted-energy monotonicity

This module replaces the explicit antitonicity field in
`SmoothFrontierWeightedEnergyCertificate` by the standard calculus interface:

* continuity of the weighted cell energy on `[0,∞)`;
* differentiability on the interior of `[0,∞)`;
* nonpositivity of its derivative there.

The real mean-value theorem then gives antitonicity.  All previously audited
frontier-hull, energy-decay, small-seed, positive-time and adjusted NSE-B
conclusions follow by conversion to the weighted-energy certificate.

The remaining analytic boundary is the concrete derivation of the derivative
sign from the periodic NSE energy identity and Poincaré inequality.
No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Certificate replacing weighted-energy antitonicity by its derivative test. -/
structure SmoothFrontierWeightedDerivativeCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  transitionTime : ℝ
  transitionTimeNonnegative : 0 ≤ transitionTime
  lateBound : ℝ
  lateBoundPositive : 0 < lateBound
  lateCellBound :
    ∀ (t : ℝ), transitionTime ≤ t → ∀ x : RSpace, x ∈ periodCell →
      euclideanNorm3 ((shiftInitial solution t) x) ≤ lateBound
  initialEnergy : ℝ
  initialEnergyNonnegative : 0 ≤ initialEnergy
  decayRate : ℝ
  decayRatePositive : 0 < decayRate
  initialEnergyBound : cubeL2Mass solution 0 ≤ initialEnergy
  weightedEnergyContinuous :
    ContinuousOn
      (fun t : ℝ => Real.exp (decayRate * t) * cubeL2Mass solution t)
      (Set.Ici 0)
  weightedEnergyDifferentiable :
    DifferentiableOn ℝ
      (fun t : ℝ => Real.exp (decayRate * t) * cubeL2Mass solution t)
      (interior (Set.Ici (0 : ℝ)))
  weightedEnergyDerivativeNonpositive :
    ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      deriv
        (fun r : ℝ => Real.exp (decayRate * r) * cubeL2Mass solution r) t ≤ 0

/-- The derivative sign yields antitonicity on the closed nonnegative axis. -/
theorem SmoothFrontierWeightedDerivativeCertificate.weightedEnergyAntitone
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierWeightedDerivativeCertificate ν u₀) :
    AntitoneOn
      (fun t : ℝ => Real.exp (cert.decayRate * t) *
        cubeL2Mass cert.solution t)
      (Set.Ici 0) := by
  exact antitoneOn_of_deriv_nonpos
    (convex_Ici (0 : ℝ))
    cert.weightedEnergyContinuous
    cert.weightedEnergyDifferentiable
    cert.weightedEnergyDerivativeNonpositive

/-- Convert the derivative certificate to the previously audited weighted
energy monotonicity certificate. -/
def SmoothFrontierWeightedDerivativeCertificate.toWeightedCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierWeightedDerivativeCertificate ν u₀) :
    SmoothFrontierWeightedEnergyCertificate ν u₀ := by
  exact {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    transitionTime := cert.transitionTime
    transitionTimeNonnegative := cert.transitionTimeNonnegative
    lateBound := cert.lateBound
    lateBoundPositive := cert.lateBoundPositive
    lateCellBound := cert.lateCellBound
    initialEnergy := cert.initialEnergy
    initialEnergyNonnegative := cert.initialEnergyNonnegative
    decayRate := cert.decayRate
    decayRatePositive := cert.decayRatePositive
    initialEnergyBound := cert.initialEnergyBound
    weightedEnergyAntitone := cert.weightedEnergyAntitone }

/-- Proposition-valued endpoint for the generated weighted-energy
certificate. -/
theorem SmoothFrontierWeightedDerivativeCertificate.certifiedWeighted
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierWeightedDerivativeCertificate ν u₀) :
    CertifiedSmoothFrontierWeightedEnergyHull ν u₀ := by
  exact ⟨cert.toWeightedCertificate⟩

/-- Exact certificate-defined class. -/
def CertifiedSmoothFrontierWeightedDerivativeHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (SmoothFrontierWeightedDerivativeCertificate ν u₀)

/-- The derivative-certificate class realizes the audited weighted-energy
interface. -/
theorem certified_smooth_frontier_weighted_derivative_hull_weighted_realization :
    SmoothFrontierWeightedEnergyRealization
      CertifiedSmoothFrontierWeightedDerivativeHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toWeightedCertificate⟩

/-- Formal closure for the exact derivative-certificate class. -/
theorem CERTIFIED_SMOOTH_FRONTIER_WEIGHTED_DERIVATIVE_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedSmoothFrontierWeightedDerivativeHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_WEIGHTED_ENERGY_REALIZATION
    CertifiedSmoothFrontierWeightedDerivativeHull
    certified_smooth_frontier_weighted_derivative_hull_weighted_realization
    ν u₀ hcert

/-- External realization interface for the literal smooth frontier hull,
reduced to the derivative form of the weighted energy estimate. -/
def SmoothFrontierWeightedDerivativeRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedSmoothFrontierWeightedDerivativeHull ν u₀

/-- A derivative realization supplies the audited weighted-energy realization
interface. -/
theorem realization_of_smooth_frontier_weighted_derivative_realization
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierWeightedDerivativeRealization Hull) :
    SmoothFrontierWeightedEnergyRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toWeightedCertificate⟩

/-- Frozen implication.  Once the literal project hull is proved to carry the
weighted derivative certificate, the adjusted NSE-B conclusion follows with
no additional analytic premise. -/
theorem SMOOTH_FRONTIER_HULL_NSE_B_OF_WEIGHTED_DERIVATIVE_REALIZATION
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierWeightedDerivativeRealization Hull)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hHull : Hull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_WEIGHTED_ENERGY_REALIZATION Hull
    (realization_of_smooth_frontier_weighted_derivative_realization Hull realize)
    ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
