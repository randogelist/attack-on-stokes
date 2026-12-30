import FrontierArchive.ThreeFile.Collatz
import FrontierArchive.Development.FrontierA

set_option autoImplicit false

/-!
# Frontier A / Collatz equivalence

This file contains no restart construction.  It only joins the public Collatz
statement from `Collatz.lean` to the public Frontier-A theorem from
`FrontierA.lean`.
-/

noncomputable section

namespace CollatzFrontierA

open CollatzActualProfile

/-- The one-line contradiction at the public boundary. -/
theorem FRONTIER_A_MAZUR_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensity)
    (hFrontierA : FrontierA) :
    CollatzProblem.Collatz := by
  by_contra hNot
  rcases STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR hMazur hNot with
    ⟨δ, hδ, N₀, hFloor⟩
  rcases hFrontierA δ hδ N₀ with ⟨N, hN, hSmall⟩
  have hLarge : δ < layerMax N := hFloor N hN
  linarith

/-- If Collatz holds, every bad layer vanishes, hence Frontier A holds. -/
theorem COLLATZ_IMPLIES_FRONTIER_A
    (hCollatz : CollatzProblem.Collatz) : FrontierA :=
  ACTUAL_FRONTIER_OF_COLLATZ hCollatz

/-- Under the fixed-target Mazur input, Frontier A is exactly ordinary Collatz. -/
theorem FRONTIER_A_IFF_COLLATZ
    (hMazur : MazurPredecessorDensity) :
    FrontierA ↔ CollatzProblem.Collatz := by
  constructor
  · exact FRONTIER_A_MAZUR_IMPLIES_COLLATZ hMazur
  · exact COLLATZ_IMPLIES_FRONTIER_A



/-- A concrete Frontier majorant certificate plus Mazur closes ordinary Collatz. -/
theorem FRONTIER_MAJORANT_MAZUR_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensity)
    (C : FrontierMajorantCertificate) :
    CollatzProblem.Collatz :=
  FRONTIER_A_MAZUR_IMPLIES_COLLATZ hMazur
    (FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A C)

/-- Under Mazur, constructing a Frontier majorant certificate is sufficient for
ordinary Collatz, with no additional dynamical hypothesis. -/
theorem FRONTIER_MAJORANT_SUFFICIENT_UNDER_MAZUR
    (hMazur : MazurPredecessorDensity) :
    FrontierMajorantCertificate → CollatzProblem.Collatz :=
  FRONTIER_MAJORANT_MAZUR_IMPLIES_COLLATZ hMazur

end CollatzFrontierA

#print CollatzProblem.C
#print CollatzProblem.Collatz
#print CollatzFrontierA.FrontierA
#print CollatzFrontierA.MazurPredecessorDensity
#print CollatzFrontierA.STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
#print CollatzFrontierA.STEP2_MAZUR_GIVES_POSITIVE_PREDECESSOR_DENSITY
#print CollatzFrontierA.STEP3_DENSITY_GIVES_POSITIVE_BASIN_MASS
#print CollatzFrontierA.STEP4_DIRECT_BASIN_UPPER_BOUND
#print CollatzFrontierA.STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
#print CollatzFrontierA.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#print CollatzFrontierA.COLLATZ_IMPLIES_FRONTIER_A
#print CollatzFrontierA.FRONTIER_A_IFF_COLLATZ
#print CollatzFrontierA.FRONTIER_A_IFF_HARD_FRONTIER
#print CollatzFrontierA.FRONTIER_A_IFF_NO_POSITIVE_FLOOR
#print CollatzFrontierA.FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
#print CollatzFrontierA.FRONTIER_MAJORANT_MAZUR_IMPLIES_COLLATZ

#print axioms CollatzFrontierA.STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
#print axioms CollatzFrontierA.STEP4_DIRECT_BASIN_UPPER_BOUND
#print axioms CollatzFrontierA.STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
#print axioms CollatzFrontierA.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#print axioms CollatzFrontierA.FRONTIER_A_IFF_COLLATZ
#print axioms CollatzFrontierA.FRONTIER_A_IFF_HARD_FRONTIER
#print axioms CollatzFrontierA.FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
#print axioms CollatzFrontierA.FRONTIER_MAJORANT_MAZUR_IMPLIES_COLLATZ
