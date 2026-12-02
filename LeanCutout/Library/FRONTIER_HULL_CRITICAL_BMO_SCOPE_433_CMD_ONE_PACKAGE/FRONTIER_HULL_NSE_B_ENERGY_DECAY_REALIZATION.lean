import FRONTIER_HULL_NSE_B_SMOOTH_REALIZATION

/-!
# Exponential periodic energy decay → smooth frontier NSE-B realization

This module reduces the remaining smooth-frontier realization interface to an
explicit exponential unit-cell `L²` estimate.  Starting from:

* one concrete periodic unforced global Methlib solution;
* unit-cell quadratic and cubic integrability at nonnegative times;
* one positive uniform pointwise velocity bound; and
* an explicit estimate

  `cubeL2Mass(t) ≤ E₀ * exp (-κ t)` for `t ≥ 0`, with `κ > 0`;

it proves the order-form limit `cubeL2Mass(t) → 0`, constructs the already
audited `SmoothFrontierAnalyticCertificate`, and invokes the complete adjusted
NSE-B chain.

The literal construction of the concrete frontier-hull solution and its
periodic energy/Poincaré estimate remains the final analytic realization
boundary.  No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- A topological limit to zero at `+∞` implies the elementary order-form
`VanishesAtInfinity` predicate used by the certificate chain. -/
theorem vanishesAtInfinity_of_tendsto_zero
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    VanishesAtInfinity f := by
  intro δ hδ
  have hev : ∀ᶠ t : ℝ in atTop, f t < δ :=
    hf.eventually (Iio_mem_nhds hδ)
  rcases eventually_atTop.1 hev with ⟨T, hT⟩
  exact ⟨T, hT⟩

/-- A constant multiple of a strictly decaying real exponential vanishes at
positive infinity.  No sign condition on the constant is required. -/
theorem vanishesAtInfinity_const_mul_exp_neg
    (C κ : ℝ) (hκ : 0 < κ) :
    VanishesAtInfinity (fun t : ℝ => C * Real.exp (-(κ * t))) := by
  apply vanishesAtInfinity_of_tendsto_zero
  have hscale : Tendsto (fun t : ℝ => κ * t) atTop atTop :=
    tendsto_id.const_mul_atTop hκ
  have hcomp :
      Tendsto
        ((fun x : ℝ => Real.exp (-x)) ∘ (fun t : ℝ => κ * t))
        atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hexp :
      Tendsto (fun t : ℝ => Real.exp (-(κ * t))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hcomp
  simpa only [mul_zero] using (tendsto_const_nhds.mul hexp :
    Tendsto (fun t : ℝ => C * Real.exp (-(κ * t))) atTop (𝓝 (C * 0)))

/-- Exact analytic certificate whose only asymptotic input is a quantitative
exponential upper bound for the unit-cell quadratic mass. -/
structure SmoothFrontierEnergyDecayCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  integrableSquare :
    ∀ (t : ℝ), 0 ≤ t →
      IntegrableOn
        (fun x =>
          (euclideanNorm3 ((shiftInitial solution t) x)) ^ (2 : ℕ))
        periodCell
  integrableCube :
    ∀ (t : ℝ), 0 ≤ t →
      IntegrableOn
        (fun x =>
          (euclideanNorm3 ((shiftInitial solution t) x)) ^ (3 : ℕ))
        periodCell
  uniformBound : ℝ
  uniformBoundPositive : 0 < uniformBound
  pointwiseBound :
    ∀ (t : ℝ), 0 ≤ t → ∀ x : RSpace,
      euclideanNorm3 ((shiftInitial solution t) x) ≤ uniformBound
  initialEnergy : ℝ
  initialEnergyNonnegative : 0 ≤ initialEnergy
  decayRate : ℝ
  decayRatePositive : 0 < decayRate
  cubeL2Mass_le_exp :
    ∀ (t : ℝ), 0 ≤ t →
      cubeL2Mass solution t ≤
        initialEnergy * Real.exp (-(decayRate * t))

/-- The explicit exponential estimate implies the order-form unit-cell `L²`
decay required by the smooth realization chain. -/
theorem SmoothFrontierEnergyDecayCertificate.cubeL2MassVanishes
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyDecayCertificate ν u₀) :
    VanishesAtInfinity (cubeL2Mass cert.solution) := by
  have hmajorant :
      VanishesAtInfinity
        (fun t : ℝ =>
          cert.initialEnergy * Real.exp (-(cert.decayRate * t))) :=
    vanishesAtInfinity_const_mul_exp_neg
      cert.initialEnergy cert.decayRate cert.decayRatePositive
  intro δ hδ
  rcases hmajorant δ hδ with ⟨T, hT⟩
  refine ⟨max T 0, ?_⟩
  intro t ht
  have hTt : T ≤ t := le_trans (le_max_left T 0) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
  exact lt_of_le_of_lt (cert.cubeL2Mass_le_exp t ht0) (hT t hTt)

/-- An exponential energy-decay certificate generates the already audited
positive-time smooth analytic certificate. -/
def SmoothFrontierEnergyDecayCertificate.toSmoothCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyDecayCertificate ν u₀) :
    SmoothFrontierAnalyticCertificate ν u₀ := by
  exact {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    integrableSquare := cert.integrableSquare
    integrableCube := cert.integrableCube
    cubeL2MassVanishes := cert.cubeL2MassVanishes
    uniformBound := cert.uniformBound
    uniformBoundPositive := cert.uniformBoundPositive
    pointwiseBound := cert.pointwiseBound }

/-- Proposition-valued endpoint for the generated smooth analytic
certificate. -/
theorem SmoothFrontierEnergyDecayCertificate.certifiedSmooth
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEnergyDecayCertificate ν u₀) :
    CertifiedSmoothFrontierAnalyticHull ν u₀ := by
  exact ⟨cert.toSmoothCertificate⟩

/-- Exact class generated by concrete global solutions carrying an explicit
exponential unit-cell energy estimate and a global pointwise bound. -/
def CertifiedSmoothFrontierEnergyDecayHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (SmoothFrontierEnergyDecayCertificate ν u₀)

/-- The exponential-energy class realizes the already audited smooth analytic
interface. -/
theorem certified_smooth_frontier_energy_decay_hull_smooth_realization :
    SmoothFrontierAnalyticRealization
      CertifiedSmoothFrontierEnergyDecayHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toSmoothCertificate⟩

/-- Formal closure for the exact exponential-energy certificate class. -/
theorem CERTIFIED_SMOOTH_FRONTIER_ENERGY_DECAY_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedSmoothFrontierEnergyDecayHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_ANALYTIC_REALIZATION
    CertifiedSmoothFrontierEnergyDecayHull
    certified_smooth_frontier_energy_decay_hull_smooth_realization
    ν u₀ hcert

/-- External realization interface for the literal smooth frontier hull,
reduced to construction of the concrete solution, a uniform velocity bound,
and the explicit periodic energy-decay inequality. -/
def SmoothFrontierEnergyDecayRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedSmoothFrontierEnergyDecayHull ν u₀

/-- An exponential-energy realization supplies the audited smooth analytic
realization interface. -/
theorem realization_of_smooth_frontier_energy_decay_realization
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierEnergyDecayRealization Hull) :
    SmoothFrontierAnalyticRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toSmoothCertificate⟩

/-- Frozen final implication.  Once the literal project hull is proved to
carry the explicit exponential energy certificate, the complete adjusted
NSE-B conclusion follows with no further analytic premise. -/
theorem SMOOTH_FRONTIER_HULL_NSE_B_OF_ENERGY_DECAY_REALIZATION
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierEnergyDecayRealization Hull)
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
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_ANALYTIC_REALIZATION Hull
    (realization_of_smooth_frontier_energy_decay_realization Hull realize)
    ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
