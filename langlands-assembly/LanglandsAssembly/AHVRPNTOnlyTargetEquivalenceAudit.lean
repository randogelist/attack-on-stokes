import LanglandsAssembly.AHVRPNTOnlyTargetEquivalence

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open AHVRPNTOnlyAxiomAssembly
open AHVRPNTOnlyTargetEquivalence

/-!
# AHVRPNT-only target equivalence audit

The final existential target is checked against the exact five construction
obligations.  No target is discharged here and no new axiom is introduced.
-/

/-- A closure record contains exactly the five named obligations. -/
example (A : AnalyticClosure) : FiveAnalyticTargets :=
  fiveTargetsOfAnalyticClosure A

/-- The five obligations reconstruct the closure record. -/
example (h : FiveAnalyticTargets) : AnalyticClosure :=
  analyticClosureOfFiveTargets h

/-- Closure existence and the five-target conjunction are equivalent. -/
example : Nonempty AnalyticClosure ↔ FiveAnalyticTargets :=
  nonemptyAnalyticClosure_iff_fiveTargets

/-- The final existential target adds no hidden sixth analytic obligation. -/
example :
    AHVRPNTOnlyDirichletPLSITarget ↔ Nonempty AnalyticClosure :=
  target_iff_nonemptyAnalyticClosure

/-- Exact current target normal form. -/
example :
    AHVRPNTOnlyDirichletPLSITarget ↔ FiveAnalyticTargets :=
  AHVRPNT_ONLY_DIRICHLET_PLSI_TARGET_IFF_FIVE_ANALYTIC_TARGETS

#print axioms LanglandsAssembly.AHVRPNTOnlyTargetEquivalence.fiveTargetsOfAnalyticClosure
#print axioms LanglandsAssembly.AHVRPNTOnlyTargetEquivalence.analyticClosureOfFiveTargets
#print axioms LanglandsAssembly.AHVRPNTOnlyTargetEquivalence.nonemptyAnalyticClosure_iff_fiveTargets
#print axioms LanglandsAssembly.AHVRPNTOnlyTargetEquivalence.target_iff_nonemptyAnalyticClosure
#print axioms LanglandsAssembly.AHVRPNTOnlyTargetEquivalence.AHVRPNT_ONLY_DIRICHLET_PLSI_TARGET_IFF_FIVE_ANALYTIC_TARGETS
#print axioms LanglandsAssembly.AHVRPNTOnlyTargetEquivalence.AHVRPNT_ONLY_DIRICHLET_PLSI_OF_FIVE_TARGETS
#print axioms LanglandsAssembly.AHVRPNTOnlyAxiomAssembly.AHVRPNT_ONLY_AXIOM
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional

end LanglandsAssembly
