import LanglandsAssembly.AHVRPNTOnlyAxiomAssembly

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTOnlyTargetEquivalence

open AHVRPNTOnlyAxiomAssembly

/-!
# Exact five-target normal form for the AHVRPNT-only Dirichlet PLSI goal

The final existential target is definitionally stronger-looking than the actual
construction problem:

  ∃ A : AnalyticClosure, DirichletPLSIConclusion A.

But for every constructed `AnalyticClosure`, the Dirichlet PLSI conclusion is
already a theorem from the standing AHVRPNT root.  Therefore the final target is
equivalent to existence of `AnalyticClosure`, and hence to the conjunction of
its five construction fields.

This module introduces no new mathematical axiom and does not discharge any of
the five analytic obligations.  It only freezes their exact logical normal
form, so independent work can target the five fields without carrying the
downstream PLSI/GRH graph.
-/

/-- The five independent construction obligations as one proposition. -/
def FiveAnalyticTargets : Prop :=
  LocalDualityTarget ∧
  MovingAbelTarget ∧
  FixedTailTarget ∧
  HarmonicLiftTarget ∧
  ExactNormalizationTarget

/-- A concrete analytic closure exposes all five targets. -/
theorem fiveTargetsOfAnalyticClosure
    (A : AnalyticClosure) :
    FiveAnalyticTargets :=
  ⟨A.duality, A.movingAbel, A.fixedTail, A.harmonicLift, A.normalization⟩

/-- The five targets construct the exact closure record, with no additional
compatibility field hidden between them. -/
def analyticClosureOfFiveTargets
    (h : FiveAnalyticTargets) :
    AnalyticClosure where
  duality := h.1
  movingAbel := h.2.1
  fixedTail := h.2.2.1
  harmonicLift := h.2.2.2.1
  normalization := h.2.2.2.2

/-- Existence of the closure is exactly the five-target conjunction. -/
theorem nonemptyAnalyticClosure_iff_fiveTargets :
    Nonempty AnalyticClosure ↔ FiveAnalyticTargets := by
  constructor
  · rintro ⟨A⟩
    exact fiveTargetsOfAnalyticClosure A
  · intro h
    exact ⟨analyticClosureOfFiveTargets h⟩

/-- The final AHVRPNT-only target is equivalent to existence of the analytic
closure.  The PLSI conclusion is automatic once the closure is constructed. -/
theorem target_iff_nonemptyAnalyticClosure :
    AHVRPNTOnlyDirichletPLSITarget ↔ Nonempty AnalyticClosure := by
  constructor
  · rintro ⟨A, _hPLSI⟩
    exact ⟨A⟩
  · rintro ⟨A⟩
    exact assembleTarget A

/-- Exact normal form of the current research target. -/
theorem AHVRPNT_ONLY_DIRICHLET_PLSI_TARGET_IFF_FIVE_ANALYTIC_TARGETS :
    AHVRPNTOnlyDirichletPLSITarget ↔ FiveAnalyticTargets :=
  target_iff_nonemptyAnalyticClosure.trans
    nonemptyAnalyticClosure_iff_fiveTargets

/-- Supplying the five targets closes the existential target immediately. -/
theorem AHVRPNT_ONLY_DIRICHLET_PLSI_OF_FIVE_TARGETS
    (h : FiveAnalyticTargets) :
    AHVRPNTOnlyDirichletPLSITarget :=
  AHVRPNT_ONLY_DIRICHLET_PLSI_TARGET_IFF_FIVE_ANALYTIC_TARGETS.mpr h

/-- Conversely, any proof of the final target necessarily supplies every one
of the five currently named construction obligations. -/
theorem FIVE_ANALYTIC_TARGETS_OF_AHVRPNT_ONLY_DIRICHLET_PLSI
    (h : AHVRPNTOnlyDirichletPLSITarget) :
    FiveAnalyticTargets :=
  AHVRPNT_ONLY_DIRICHLET_PLSI_TARGET_IFF_FIVE_ANALYTIC_TARGETS.mp h

end AHVRPNTOnlyTargetEquivalence
end LanglandsAssembly
