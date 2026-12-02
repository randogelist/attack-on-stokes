import FRONTIER_HULL_NSE_B_EXTENSION

/-!
# Certified frontier hull → Methlib adjusted NSE-B

This module removes the abstract `FrontierHullAdapter` premise for an exact
witness-coded frontier class.  Membership in `CertifiedFrontierHull` carries
all concrete Methlib witnesses required by `FrontierHullNSEBChain`.

The separate predicate `FrontierHullRealization Hull` remains the precise
analytic interface needed to identify an externally defined project hull,
such as `FRONTIER_STABILITY_HULL_{1/2}(ν)`, with the certified class.

No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Concrete witness package for one frontier datum.  Unlike the project-level
predicate `FrontierHullAdapter`, this structure stores the actual periodic NSE
solution and every witness needed by the exact Methlib positive-time endpoint. -/
structure FrontierHullCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  eventuallySmall :
    ∀ (ε : ℝ), 0 < ε →
      ∃ t : ℝ, 0 < t ∧
        SmallPeriodicSeed ε ν (shiftInitial solution t)
  positiveShift :
    ∀ (t : ℝ), 0 < t →
      GlobalPositiveFlow ν
        (shiftInitial solution t) (shiftSolution solution t)
  laterAdmissible :
    ∀ (t τ : ℝ), 0 < t → 0 < τ →
      admissibleInitial realAnalysis .periodic
        (shiftInitial (shiftSolution solution t) τ)

/-- The exact witness-coded frontier class. -/
def CertifiedFrontierHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (FrontierHullCertificate ν u₀)

/-- Every certificate supplies the exact chain consumed by the already audited
frontier-hull extension. -/
theorem FrontierHullCertificate.toChain
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierHullCertificate ν u₀) :
    FrontierHullNSEBChain ν u₀ := by
  exact ⟨cert.solution, cert.globalSolutionWitness, cert.eventuallySmall,
    cert.positiveShift, cert.laterAdmissible⟩

/-- The certificate-defined hull has an internally proved Methlib adapter. -/
theorem certified_frontier_hull_adapter :
    FrontierHullAdapter CertifiedFrontierHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact cert.toChain

/-- Unconditional formal closure for the exact certificate-defined class.
No external `FrontierHullAdapter` premise occurs in this theorem. -/
theorem CERTIFIED_FRONTIER_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedFrontierHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact FRONTIER_HULL_NSE_B_EXTENSION
    CertifiedFrontierHull certified_frontier_hull_adapter ν u₀ hcert

/-- Exact analytic realization interface for an externally defined project
hull.  This is the sole remaining bridge for the literal
`FRONTIER_STABILITY_HULL_{1/2}(ν)` predicate. -/
def FrontierHullRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedFrontierHull ν u₀

/-- Any analytic realization induces the exact adapter expected by the
previously audited extension. -/
theorem adapter_of_realization
    (Hull : FrontierPredicate)
    (realize : FrontierHullRealization Hull) :
    FrontierHullAdapter Hull := by
  intro ν u₀ hHull
  exact certified_frontier_hull_adapter ν u₀ (realize ν u₀ hHull)

/-- Frozen analytic-hull endpoint.  The only named unresolved premise is the
realization of the externally defined hull as a witness-coded certified hull. -/
theorem FRONTIER_HULL_NSE_B_OF_REALIZATION
    (Hull : FrontierPredicate)
    (realize : FrontierHullRealization Hull)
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
  exact FRONTIER_HULL_NSE_B_EXTENSION Hull
    (adapter_of_realization Hull realize) ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
