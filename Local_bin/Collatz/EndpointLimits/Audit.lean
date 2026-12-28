import EndpointLimits

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

#print AdaptiveEndpoint.WeakProjectEndpointNull
#print AdaptiveEndpoint.ProjectEndpointNull
#print AdaptiveEndpoint.ProjectStoppedNull
#print ConditionalClosure.MazurInput
#print CollatzDensity.PredecessorDensity
#print CollatzDensity.OrdinaryCollatz

#check AdaptiveEndpoint.weak_project_endpoint_null
#print axioms AdaptiveEndpoint.weak_project_endpoint_null
#check AdaptiveEndpoint.project_endpoint_null_iff_liminf
#print axioms AdaptiveEndpoint.project_endpoint_null_iff_liminf
#check AdaptiveEndpoint.project_endpoint_null_iff_stopped
#print axioms AdaptiveEndpoint.project_endpoint_null_iff_stopped
#check AdaptiveEndpoint.adaptive_mass_bound
#print axioms AdaptiveEndpoint.adaptive_mass_bound
#check AdaptiveEndpoint.endpoint_limits_equivalent
#print axioms AdaptiveEndpoint.endpoint_limits_equivalent
#check AdaptiveEndpoint.project_endpoint_null_implies_bad_null
#print axioms AdaptiveEndpoint.project_endpoint_null_implies_bad_null
#check AdaptiveEndpoint.project_endpoint_null_implies_finite_class_null
#print axioms AdaptiveEndpoint.project_endpoint_null_implies_finite_class_null
#check AdaptiveEndpoint.collatz_of_mazur_and_project_endpoint_null
#print axioms AdaptiveEndpoint.collatz_of_mazur_and_project_endpoint_null
#check AdaptiveEndpoint.project_endpoint_conditional_anchor
#print axioms AdaptiveEndpoint.project_endpoint_conditional_anchor

theorem project_endpoint_closure_exact_type :
    ConditionalClosure.MazurInput → AdaptiveEndpoint.ProjectEndpointNull →
      CollatzDensity.OrdinaryCollatz :=
  AdaptiveEndpoint.collatz_of_mazur_and_project_endpoint_null

theorem weak_project_endpoint_exact_type : AdaptiveEndpoint.WeakProjectEndpointNull :=
  AdaptiveEndpoint.weak_project_endpoint_null

#print axioms project_endpoint_closure_exact_type
#print axioms weak_project_endpoint_exact_type

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #[`CollatzAP, `DensityCounts, `CollatzDensity, `FrozenOrbitReduction, `SaturationCore, `LogMass, `RepresentativeDensity, `GeometricRefinement, `NaturalToLog, `ConditionalClosure, `AdaptiveSyracuse, `AdaptiveWeights, `ValuationMoment, `ValuationResidues, `InitialValuation, `EndpointFinite, `AdaptiveEndpoint, `EndpointScaling, `StoppedEndpoint, `AdaptiveBadMass, `ProjectEndpointClosure, `GenericJointLimits, `EndpointLimits]
  let importedNames := env.header.moduleNames
  let mut totals : Array Nat := Array.replicate modules.size 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let owner := importedNames[idx.toNat]!
      for i in [:modules.size] do
        if owner == modules[i]! then
          if info.isAxiom then
            throwError "New logical postulate: {name}"
          if info.isTheorem then
            let deps ← Lean.collectAxioms name
            for dep in deps do
              unless allowed.contains dep do
                throwError "Unapproved dependency {dep} in {name}"
            totals := totals.modify i (· + 1)
  for i in [:modules.size] do
    if totals[i]! == 0 then
      throwError "No theorems found in package module {modules[i]!}"
    logInfo m!"MODULE_THEOREMS={modules[i]!}:{totals[i]!}"
  logInfo m!"THEOREMS_AUDITED={totals.foldl (· + ·) 0}"
  logInfo "AXIOM_AUDIT=PASS_STANDARD_LEAN_AXIOMS_ONLY"
  logInfo "WEAK_PROJECT_ENDPOINT_NULL=PROVED_COMPARISON_LIMINF"
  logInfo "PROJECT_ENDPOINT_NULL=ASSUMED_INDIVIDUAL_VANISHING"
  logInfo "PROJECT_ENDPOINT_NULL_LIMINF_EQUIVALENCE=PROVED"
  logInfo "ADAPTIVE_ENDPOINT_CONDITIONAL_CLOSURE=PASS"
  logInfo "EXTERNAL_MAZUR=ASSUMED_EXPLICIT_PARAMETER"
  logInfo "TAO_TAIL_INPUT=NOT_REQUIRED"
  logInfo "FINITE_CLASS_NULL=DERIVED_FROM_PROJECT_LIMIT"
  logInfo "UNCONDITIONAL_COLLATZ=NOT_PROVED"
