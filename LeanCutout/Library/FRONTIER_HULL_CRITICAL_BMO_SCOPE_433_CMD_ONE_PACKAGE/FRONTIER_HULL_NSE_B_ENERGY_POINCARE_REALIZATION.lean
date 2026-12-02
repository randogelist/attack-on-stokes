import FRONTIER_HULL_NSE_B_WEIGHTED_ENERGY_DERIVATIVE_REALIZATION

/-!
# Energy identity + Poincaré → weighted-energy derivative sign

This module replaces the weighted derivative-sign field by the standard
periodic energy/Poincaré interface:

* continuity of the cell `L²` energy on the nonnegative axis;
* an exact `HasDerivAt` energy identity with a nonnegative dissipation carrier;
* a Poincaré estimate comparing the damping term to the cell energy.

The product rule then yields nonpositivity of the derivative of
`exp (κ t) * cubeL2Mass solution t`.  All previously audited monotonicity,
energy-decay, eventual-cell, small-seed, positive-time and adjusted NSE-B
conclusions follow by conversion to the derivative certificate.

No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Certificate exposing the exact periodic energy identity and Poincaré
estimate needed to obtain the weighted-energy derivative sign. -/
structure SmoothFrontierEnergyPoincareCertificate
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
  dissipation : ℝ → ℝ
  energyContinuous :
    ContinuousOn (cubeL2Mass solution) (Set.Ici 0)
  energyHasDerivAt :
    ∀ (t : ℝ), 0 < t →
      HasDerivAt (cubeL2Mass solution)
        (-2 * ν.val * dissipation t) t
  poincareEstimate :
    ∀ (t : ℝ), 0 < t →
      decayRate * cubeL2Mass solution t ≤
        2 * ν.val * dissipation t

/-- Product-rule derivative of the weighted energy. -/
theorem SmoothFrontierEnergyPoincareCertificate.weightedEnergyHasDerivAt
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyPoincareCertificate ν u₀)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun r : ℝ => Real.exp (cert.decayRate * r) *
        cubeL2Mass cert.solution r)
      (Real.exp (cert.decayRate * t) *
        (cert.decayRate * cubeL2Mass cert.solution t -
          2 * ν.val * cert.dissipation t)) t := by
  have hlinear :
      HasDerivAt (fun r : ℝ => cert.decayRate * r) cert.decayRate t := by
    simpa using (hasDerivAt_id t).const_mul cert.decayRate
  have hexp :
      HasDerivAt (fun r : ℝ => Real.exp (cert.decayRate * r))
        (Real.exp (cert.decayRate * t) * cert.decayRate) t := by
    simpa [mul_comm] using hlinear.exp
  have henergy := cert.energyHasDerivAt t ht
  have hmul :
      HasDerivAt
        (fun r : ℝ => Real.exp (cert.decayRate * r) *
          cubeL2Mass cert.solution r)
        ((Real.exp (cert.decayRate * t) * cert.decayRate) *
            cubeL2Mass cert.solution t +
          Real.exp (cert.decayRate * t) *
            (-2 * ν.val * cert.dissipation t)) t :=
    hexp.mul henergy
  have hcoeff :
      (Real.exp (cert.decayRate * t) * cert.decayRate) *
            cubeL2Mass cert.solution t +
          Real.exp (cert.decayRate * t) *
            (-2 * ν.val * cert.dissipation t) =
        Real.exp (cert.decayRate * t) *
          (cert.decayRate * cubeL2Mass cert.solution t -
            2 * ν.val * cert.dissipation t) := by
    ring
  rw [← hcoeff]
  exact hmul

/-- Continuity of the unweighted energy gives continuity of the weighted
energy on the closed nonnegative axis. -/
theorem SmoothFrontierEnergyPoincareCertificate.weightedEnergyContinuous
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyPoincareCertificate ν u₀) :
    ContinuousOn
      (fun t : ℝ => Real.exp (cert.decayRate * t) *
        cubeL2Mass cert.solution t)
      (Set.Ici 0) := by
  have hexp : Continuous (fun t : ℝ => Real.exp (cert.decayRate * t)) := by
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact hexp.continuousOn.mul cert.energyContinuous

/-- Exact energy differentiability gives weighted-energy differentiability on
strictly positive times. -/
theorem SmoothFrontierEnergyPoincareCertificate.weightedEnergyDifferentiable
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyPoincareCertificate ν u₀) :
    DifferentiableOn ℝ
      (fun t : ℝ => Real.exp (cert.decayRate * t) *
        cubeL2Mass cert.solution t)
      (interior (Set.Ici (0 : ℝ))) := by
  intro t ht
  have htpos : 0 < t := by
    simpa only [interior_Ici, Set.mem_Ioi] using ht
  exact (cert.weightedEnergyHasDerivAt t htpos).differentiableAt.differentiableWithinAt

/-- The Poincaré estimate makes the weighted-energy derivative nonpositive. -/
theorem SmoothFrontierEnergyPoincareCertificate.weightedEnergyDerivativeNonpositive
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyPoincareCertificate ν u₀) :
    ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      deriv
        (fun r : ℝ => Real.exp (cert.decayRate * r) *
          cubeL2Mass cert.solution r) t ≤ 0 := by
  intro t ht
  have htpos : 0 < t := by
    simpa only [interior_Ici, Set.mem_Ioi] using ht
  have hderiv := cert.weightedEnergyHasDerivAt t htpos
  rw [hderiv.deriv]
  have hbracket :
      cert.decayRate * cubeL2Mass cert.solution t -
          2 * ν.val * cert.dissipation t ≤ 0 := by
    exact sub_nonpos.mpr (cert.poincareEstimate t htpos)
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hbracket

/-- Convert the energy/Poincaré certificate to the previously audited
weighted-derivative certificate. -/
def SmoothFrontierEnergyPoincareCertificate.toWeightedDerivativeCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyPoincareCertificate ν u₀) :
    SmoothFrontierWeightedDerivativeCertificate ν u₀ := by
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
    weightedEnergyContinuous := cert.weightedEnergyContinuous
    weightedEnergyDifferentiable := cert.weightedEnergyDifferentiable
    weightedEnergyDerivativeNonpositive :=
      cert.weightedEnergyDerivativeNonpositive }

/-- Proposition-valued endpoint for the generated derivative certificate. -/
theorem SmoothFrontierEnergyPoincareCertificate.certifiedDerivative
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyPoincareCertificate ν u₀) :
    CertifiedSmoothFrontierWeightedDerivativeHull ν u₀ := by
  exact ⟨cert.toWeightedDerivativeCertificate⟩

/-- Exact certificate-defined class. -/
def CertifiedSmoothFrontierEnergyPoincareHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (SmoothFrontierEnergyPoincareCertificate ν u₀)

/-- The energy/Poincaré class realizes the audited weighted-derivative
interface. -/
theorem certified_smooth_frontier_energy_poincare_hull_derivative_realization :
    SmoothFrontierWeightedDerivativeRealization
      CertifiedSmoothFrontierEnergyPoincareHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toWeightedDerivativeCertificate⟩

/-- Formal closure for the exact energy/Poincaré certificate class. -/
theorem CERTIFIED_SMOOTH_FRONTIER_ENERGY_POINCARE_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedSmoothFrontierEnergyPoincareHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_WEIGHTED_DERIVATIVE_REALIZATION
    CertifiedSmoothFrontierEnergyPoincareHull
    certified_smooth_frontier_energy_poincare_hull_derivative_realization
    ν u₀ hcert

/-- External realization interface for the literal smooth frontier hull,
reduced to the concrete energy identity and Poincaré estimate. -/
def SmoothFrontierEnergyPoincareRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedSmoothFrontierEnergyPoincareHull ν u₀

/-- An energy/Poincaré realization supplies the audited weighted-derivative
realization interface. -/
theorem realization_of_smooth_frontier_energy_poincare_realization
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierEnergyPoincareRealization Hull) :
    SmoothFrontierWeightedDerivativeRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toWeightedDerivativeCertificate⟩

/-- Frozen implication.  Once the literal project hull is proved to carry the
energy/Poincaré certificate, the adjusted NSE-B conclusion follows with no
additional analytic premise. -/
theorem SMOOTH_FRONTIER_HULL_NSE_B_OF_ENERGY_POINCARE_REALIZATION
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierEnergyPoincareRealization Hull)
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
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_WEIGHTED_DERIVATIVE_REALIZATION Hull
    (realization_of_smooth_frontier_energy_poincare_realization Hull realize)
    ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
