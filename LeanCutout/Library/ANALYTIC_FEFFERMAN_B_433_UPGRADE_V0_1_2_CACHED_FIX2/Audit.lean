import ANALYTIC_FEFFERMAN_B

open Set
open Fefferman Fefferman.ConcreteReal
open CondFeffB AnalyticFeffermanB

example : SpatiallyAnalyticSigmaPeriodicInitial shearDatum :=
  shearDatum_spatiallyAnalytic_sigma_periodic

example (ν : PositiveViscosity realAnalysis) :
    ¬ AnalyticWithinAt ℝ (fun t : ℝ => shearProfile ν.val t 0) (Ici 0) 0 :=
  shearTrace_not_timeAnalyticAtZero ν

example : ANALYTIC_FEFFERMAN_B ↔ Fefferman.B realAnalysis :=
  ANALYTIC_FEFFERMAN_B_iff_repository_B

example : ¬ ANALYTIC_FEFFERMAN_B :=
  ANALYTIC_FEFFERMAN_B_OBSTRUCT

#print axioms AnalyticFeffermanB.globalSolution_timeAnalyticAtZero
#print axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_iff_repository_B
#print axioms AnalyticFeffermanB.shearDatum_spatiallyAnalytic_sigma_periodic
#print axioms AnalyticFeffermanB.shearTrace_not_timeAnalyticAtZero
#print axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_COUNTEREXAMPLE
#print axioms AnalyticFeffermanB.ANALYTIC_FEFFERMAN_B_OBSTRUCT
