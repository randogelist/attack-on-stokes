import ANALYTIC_FEFFERMAN_B
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

elab "assert_standard_axioms " n:ident : command => do
  let decl ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwError "{decl} depends on unapproved axiom {ax}"
  logInfo m!"AXIOM_AUDIT_PASS=[{decl}]"

#print axioms AnalyticFeffermanB.globalSolution_timeAnalyticAtZero
assert_standard_axioms AnalyticFeffermanB.globalSolution_timeAnalyticAtZero

#print axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_iff_repository_B
assert_standard_axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_iff_repository_B

#print axioms AnalyticFeffermanB.shearDatum_spatiallyAnalytic_sigma_periodic
assert_standard_axioms AnalyticFeffermanB.shearDatum_spatiallyAnalytic_sigma_periodic

#print axioms AnalyticFeffermanB.shearTrace_not_timeAnalyticAtZero
assert_standard_axioms AnalyticFeffermanB.shearTrace_not_timeAnalyticAtZero

#print axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_COUNTEREXAMPLE
assert_standard_axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_COUNTEREXAMPLE

#print axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_OBSTRUCT
assert_standard_axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_OBSTRUCT
