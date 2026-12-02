import FRONTIER_HULL_NSE_B_ENERGY_DECAY_REALIZATION

/-!
# Compact-cell integrability from the concrete smooth Methlib solution

This module removes the explicit unit-cell `L²` and `L³` integrability fields
from the frontier energy-decay certificate.  For a concrete periodic global
Methlib solution, the velocity is smooth on the closed positive half-space.
Each nonnegative-time spatial slice is therefore continuous, its Euclidean
norm and every natural power are continuous, and compactness of the unit cell
gives integrability automatically.

The remaining analytic fields are exactly:

* one concrete periodic unforced global solution;
* one positive global pointwise velocity bound; and
* one explicit exponential unit-cell `L²` estimate.

No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Restrict closed-half-space smoothness to an arbitrary nonnegative spatial
slice. -/
theorem smoothSpatial_time_slice
    (f : RSpace → ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hf : smoothClosedHalfSpaceReal f) :
    smoothSpatialReal (fun x => f x t) := by
  let embed : RSpace → RSpace × ℝ := fun x => (x, t)
  have hembed : ContDiff ℝ ⊤ embed :=
    contDiff_id.prodMk contDiff_const
  have hmaps : Set.MapsTo embed Set.univ
      {z : RSpace × ℝ | 0 ≤ z.2} := by
    intro x hx
    change 0 ≤ t
    exact ht
  unfold smoothClosedHalfSpaceReal at hf
  have hcomp : ContDiffOn ℝ ⊤
      ((fun z : RSpace × ℝ => f z.1 z.2) ∘ embed) Set.univ :=
    hf.comp hembed.contDiffOn hmaps
  have hcomp' : ContDiff ℝ ⊤
      ((fun z : RSpace × ℝ => f z.1 z.2) ∘ embed) :=
    contDiffOn_univ.mp hcomp
  unfold smoothSpatialReal
  simpa [embed, Function.comp_def] using hcomp'

/-- Every velocity component of a concrete periodic global solution is
continuous on each nonnegative-time spatial slice. -/
theorem globalSolution_velocity_component_continuous
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin 3) :
    Continuous (fun x : RSpace => s.velocity x t i) := by
  rcases hs with ⟨_hmomentum, _hsolenoidal, _hinitial,
    _hperiodic, hsmooth, _hpressurePeriodic⟩
  rcases hsmooth with ⟨hsmoothVelocity, _hsmoothPressure⟩
  have hslice : smoothSpatialReal (fun x : RSpace => s.velocity x t i) :=
    smoothSpatial_time_slice (fun x r => s.velocity x r i) t ht
      (hsmoothVelocity i)
  unfold smoothSpatialReal at hslice
  exact hslice.continuous

/-- The concrete Euclidean velocity norm is continuous on each nonnegative
spatial slice of a concrete global solution. -/
theorem globalSolution_euclideanNorm3_continuous
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s)
    (t : ℝ) (ht : 0 ≤ t) :
    Continuous (fun x : RSpace => euclideanNorm3 (s.velocity x t)) := by
  have h0 : Continuous (fun x : RSpace => s.velocity x t 0) :=
    globalSolution_velocity_component_continuous ν u₀ s hs t ht 0
  have h1 : Continuous (fun x : RSpace => s.velocity x t 1) :=
    globalSolution_velocity_component_continuous ν u₀ s hs t ht 1
  have h2 : Continuous (fun x : RSpace => s.velocity x t 2) :=
    globalSolution_velocity_component_continuous ν u₀ s hs t ht 2
  have hsq : Continuous (fun x : RSpace => normSq3 (s.velocity x t)) := by
    unfold normSq3
    exact ((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)
  unfold euclideanNorm3
  exact hsq.sqrt

/-- Every natural power of the velocity norm is integrable on the compact unit
cell.  Thus the square/cube integrability fields used by the previous
certificates are consequences of the concrete global-solution smoothness. -/
theorem globalSolution_integrable_norm_pow_periodCell
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    IntegrableOn
      (fun x => (euclideanNorm3 ((shiftInitial s t) x)) ^ n)
      periodCell := by
  have hnorm : Continuous
      (fun x : RSpace => euclideanNorm3 (s.velocity x t)) :=
    globalSolution_euclideanNorm3_continuous ν u₀ s hs t ht
  have hpow : Continuous
      (fun x : RSpace => (euclideanNorm3 ((shiftInitial s t) x)) ^ n) := by
    change Continuous (fun x : RSpace => (euclideanNorm3 (s.velocity x t)) ^ n)
    exact (continuous_pow n).comp hnorm
  have hcompact : IsCompact periodCell := by
    unfold periodCell
    exact isCompact_Icc
  exact hpow.continuousOn.integrableOn_compact hcompact

/-- Energy-decay certificate with compact-cell integrability omitted because it
is derived from the concrete smooth global solution. -/
structure SmoothFrontierCompactEnergyCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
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

/-- Automatic square integrability on the period cell. -/
theorem SmoothFrontierCompactEnergyCertificate.integrableSquare
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierCompactEnergyCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn
      (fun x =>
        (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (2 : ℕ))
      periodCell := by
  exact globalSolution_integrable_norm_pow_periodCell ν u₀ cert.solution
    cert.globalSolutionWitness t ht 2

/-- Automatic cubic integrability on the period cell. -/
theorem SmoothFrontierCompactEnergyCertificate.integrableCube
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierCompactEnergyCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn
      (fun x =>
        (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (3 : ℕ))
      periodCell := by
  exact globalSolution_integrable_norm_pow_periodCell ν u₀ cert.solution
    cert.globalSolutionWitness t ht 3

/-- The compact certificate generates the previously audited exponential
energy-decay certificate. -/
def SmoothFrontierCompactEnergyCertificate.toEnergyDecayCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierCompactEnergyCertificate ν u₀) :
    SmoothFrontierEnergyDecayCertificate ν u₀ := by
  exact {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    integrableSquare := cert.integrableSquare
    integrableCube := cert.integrableCube
    uniformBound := cert.uniformBound
    uniformBoundPositive := cert.uniformBoundPositive
    pointwiseBound := cert.pointwiseBound
    initialEnergy := cert.initialEnergy
    initialEnergyNonnegative := cert.initialEnergyNonnegative
    decayRate := cert.decayRate
    decayRatePositive := cert.decayRatePositive
    cubeL2Mass_le_exp := cert.cubeL2Mass_le_exp }

/-- Proposition-valued endpoint for the generated exponential certificate. -/
theorem SmoothFrontierCompactEnergyCertificate.certifiedEnergyDecay
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierCompactEnergyCertificate ν u₀) :
    CertifiedSmoothFrontierEnergyDecayHull ν u₀ := by
  exact ⟨cert.toEnergyDecayCertificate⟩

/-- Exact class generated by concrete smooth global solutions with a pointwise
bound and exponential energy estimate; cell integrability is automatic. -/
def CertifiedSmoothFrontierCompactEnergyHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (SmoothFrontierCompactEnergyCertificate ν u₀)

/-- The compact certificate class realizes the audited energy-decay interface. -/
theorem certified_smooth_frontier_compact_energy_hull_energy_realization :
    SmoothFrontierEnergyDecayRealization
      CertifiedSmoothFrontierCompactEnergyHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toEnergyDecayCertificate⟩

/-- Formal closure for the compact-energy certificate class. -/
theorem CERTIFIED_SMOOTH_FRONTIER_COMPACT_ENERGY_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedSmoothFrontierCompactEnergyHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_ENERGY_DECAY_REALIZATION
    CertifiedSmoothFrontierCompactEnergyHull
    certified_smooth_frontier_compact_energy_hull_energy_realization
    ν u₀ hcert

/-- External realization interface for the literal smooth frontier hull with
all compact-cell integrability obligations removed. -/
def SmoothFrontierCompactEnergyRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedSmoothFrontierCompactEnergyHull ν u₀

/-- A compact-energy realization supplies the audited energy-decay interface. -/
theorem realization_of_smooth_frontier_compact_energy_realization
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierCompactEnergyRealization Hull) :
    SmoothFrontierEnergyDecayRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toEnergyDecayCertificate⟩

/-- Frozen implication.  After construction of the concrete smooth frontier
solution, its pointwise bound and exponential energy estimate, the complete
adjusted NSE-B conclusion follows; compact-cell integrability is automatic. -/
theorem SMOOTH_FRONTIER_HULL_NSE_B_OF_COMPACT_ENERGY_REALIZATION
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierCompactEnergyRealization Hull)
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
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_ENERGY_DECAY_REALIZATION Hull
    (realization_of_smooth_frontier_compact_energy_realization Hull realize)
    ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
