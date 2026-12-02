import FRONTIER_HULL_NSE_B_EVENTUAL_CELL_BOUND_REALIZATION

/-!
# Weighted energy monotonicity → eventual-cell frontier NSE-B realization

This module replaces the explicit exponential cell-energy estimate by the
canonical monotonicity statement

  `AntitoneOn (fun t => exp (κ t) * cubeL2Mass s t) (Ici 0)`.

Together with the initial-energy bound, this yields

  `cubeL2Mass s t ≤ E₀ * exp (-(κ*t))`

for every nonnegative time.  The previously audited eventual-cell chain then
supplies the complete adjusted NSE-B conclusion.

The remaining analytic boundary is the concrete proof of weighted-energy
monotonicity from the periodic NSE energy identity and Poincaré inequality.
No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Certificate whose decay input is weighted-energy monotonicity rather than
an already solved exponential estimate. -/
structure SmoothFrontierWeightedEnergyCertificate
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
  weightedEnergyAntitone :
    AntitoneOn
      (fun t : ℝ => Real.exp (decayRate * t) * cubeL2Mass solution t)
      (Set.Ici 0)

/-- Weighted-energy monotonicity gives the quantitative exponential estimate
required by the previous realization certificate. -/
theorem SmoothFrontierWeightedEnergyCertificate.cubeL2Mass_le_exp
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierWeightedEnergyCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) :
    cubeL2Mass cert.solution t ≤
      cert.initialEnergy * Real.exp (-(cert.decayRate * t)) := by
  have hzero : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ (0 : ℝ)
    exact le_rfl
  have htmem : t ∈ Set.Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ t
    exact ht
  have hmono :
      Real.exp (cert.decayRate * t) * cubeL2Mass cert.solution t ≤
        Real.exp (cert.decayRate * (0 : ℝ)) *
          cubeL2Mass cert.solution (0 : ℝ) := by
    exact cert.weightedEnergyAntitone hzero htmem ht
  have hweighted :
      Real.exp (cert.decayRate * t) * cubeL2Mass cert.solution t ≤
        cert.initialEnergy := by
    calc
      Real.exp (cert.decayRate * t) * cubeL2Mass cert.solution t
          ≤ Real.exp (cert.decayRate * 0) * cubeL2Mass cert.solution 0 := hmono
      _ = cubeL2Mass cert.solution 0 := by simp
      _ ≤ cert.initialEnergy := cert.initialEnergyBound
  have hexp : 0 < Real.exp (cert.decayRate * t) := Real.exp_pos _
  have hdiv :
      cubeL2Mass cert.solution t ≤
        cert.initialEnergy / Real.exp (cert.decayRate * t) := by
    apply (le_div_iff₀ hexp).2
    simpa [mul_comm] using hweighted
  calc
    cubeL2Mass cert.solution t
        ≤ cert.initialEnergy / Real.exp (cert.decayRate * t) := hdiv
    _ = cert.initialEnergy * Real.exp (-(cert.decayRate * t)) := by
      rw [Real.exp_neg]
      simp only [div_eq_mul_inv]

/-- Convert weighted monotonicity into the already audited eventual-cell
energy certificate. -/
def SmoothFrontierWeightedEnergyCertificate.toEventualCellCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierWeightedEnergyCertificate ν u₀) :
    SmoothFrontierEventualCellEnergyCertificate ν u₀ := by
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
    cubeL2Mass_le_exp := cert.cubeL2Mass_le_exp }

/-- Proposition-valued endpoint for the generated eventual-cell certificate. -/
theorem SmoothFrontierWeightedEnergyCertificate.certifiedEventualCell
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierWeightedEnergyCertificate ν u₀) :
    CertifiedSmoothFrontierEventualCellEnergyHull ν u₀ := by
  exact ⟨cert.toEventualCellCertificate⟩

/-- Exact certificate-defined class. -/
def CertifiedSmoothFrontierWeightedEnergyHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (SmoothFrontierWeightedEnergyCertificate ν u₀)

/-- The certificate-defined class realizes the audited eventual-cell
interface. -/
theorem certified_smooth_frontier_weighted_energy_hull_eventual_realization :
    SmoothFrontierEventualCellEnergyRealization
      CertifiedSmoothFrontierWeightedEnergyHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toEventualCellCertificate⟩

/-- Formal closure for the exact weighted-energy certificate class. -/
theorem CERTIFIED_SMOOTH_FRONTIER_WEIGHTED_ENERGY_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedSmoothFrontierWeightedEnergyHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_EVENTUAL_CELL_ENERGY_REALIZATION
    CertifiedSmoothFrontierWeightedEnergyHull
    certified_smooth_frontier_weighted_energy_hull_eventual_realization
    ν u₀ hcert

/-- External realization interface for the literal smooth frontier hull,
reduced to construction of the concrete global solution, an eventual cell
bound, and weighted-energy monotonicity. -/
def SmoothFrontierWeightedEnergyRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedSmoothFrontierWeightedEnergyHull ν u₀

/-- A weighted-energy realization supplies the audited eventual-cell
realization interface. -/
theorem realization_of_smooth_frontier_weighted_energy_realization
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierWeightedEnergyRealization Hull) :
    SmoothFrontierEventualCellEnergyRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toEventualCellCertificate⟩

/-- Frozen implication.  Once the literal project hull is proved to carry the
weighted-energy certificate, the adjusted NSE-B conclusion follows with no
additional analytic premise. -/
theorem SMOOTH_FRONTIER_HULL_NSE_B_OF_WEIGHTED_ENERGY_REALIZATION
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierWeightedEnergyRealization Hull)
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
  exact SMOOTH_FRONTIER_HULL_NSE_B_OF_EVENTUAL_CELL_ENERGY_REALIZATION Hull
    (realization_of_smooth_frontier_weighted_energy_realization Hull realize)
    ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
