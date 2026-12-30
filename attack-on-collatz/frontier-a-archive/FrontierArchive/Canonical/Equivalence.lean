import FrontierArchive.ThreeFile.Collatz
import FrontierArchive.Canonical.FrontierA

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



/-- Under the fixed-target Mazur theorem, regularity of the *explicitly
constructed* canonical Frontier object is exactly ordinary Collatz. -/
theorem CONSTRUCTED_FRONTIER_A_IFF_COLLATZ
    (hMazur : MazurPredecessorDensity) :
    ConstructedFrontierA ↔ CollatzProblem.Collatz := by
  calc
    ConstructedFrontierA ↔ FrontierA := CONSTRUCTED_FRONTIER_A_IFF_FRONTIER_A
    _ ↔ CollatzProblem.Collatz := FRONTIER_A_IFF_COLLATZ hMazur

/-- Forward direction of the constructed-object equivalence. -/
theorem CONSTRUCTED_FRONTIER_A_MAZUR_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensity)
    (hRegular : ConstructedFrontierA) :
    CollatzProblem.Collatz :=
  (CONSTRUCTED_FRONTIER_A_IFF_COLLATZ hMazur).mp hRegular

/-- Reverse direction: ordinary Collatz forces regularity of the canonical
constructed Frontier object. -/
theorem COLLATZ_IMPLIES_CONSTRUCTED_FRONTIER_A
    (hCollatz : CollatzProblem.Collatz) :
    ConstructedFrontierA :=
  CONSTRUCTED_FRONTIER_A_IFF_FRONTIER_A.mpr
    (COLLATZ_IMPLIES_FRONTIER_A hCollatz)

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

/-- The exact construction/equivalence theorem: under Mazur, existence of an
actual sound cofinally-small Frontier certificate is equivalent to Collatz. -/
theorem EXISTS_FRONTIER_MAJORANT_CERTIFICATE_IFF_COLLATZ
    (hMazur : MazurPredecessorDensity) :
    Nonempty FrontierMajorantCertificate ↔ CollatzProblem.Collatz := by
  calc
    Nonempty FrontierMajorantCertificate ↔ FrontierA :=
      FRONTIER_A_IFF_EXISTS_MAJORANT_CERTIFICATE.symm
    _ ↔ CollatzProblem.Collatz := FRONTIER_A_IFF_COLLATZ hMazur

end CollatzFrontierA

#print CollatzProblem.C
#print CollatzProblem.Collatz
#print CollatzFrontierA.FrontierA
#print CollatzFrontierA.FrontierConstruction
#print CollatzFrontierA.canonicalFrontier
#print CollatzFrontierA.FrontierRegularity
#print CollatzFrontierA.ConstructedFrontierA
#print CollatzFrontierA.CONSTRUCTED_FRONTIER_A_IFF_FRONTIER_A
#print CollatzFrontierA.MazurPredecessorDensity
#print CollatzFrontierA.STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
#print CollatzFrontierA.STEP2_MAZUR_GIVES_POSITIVE_PREDECESSOR_DENSITY
#print CollatzFrontierA.STEP3_DENSITY_GIVES_POSITIVE_BASIN_MASS
#print CollatzFrontierA.STEP4_DIRECT_BASIN_UPPER_BOUND
#print CollatzFrontierA.STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
#print CollatzFrontierA.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#print CollatzFrontierA.COLLATZ_IMPLIES_FRONTIER_A
#print CollatzFrontierA.FRONTIER_A_IFF_COLLATZ
#print CollatzFrontierA.CONSTRUCTED_FRONTIER_A_IFF_COLLATZ
#print CollatzFrontierA.COLLATZ_IMPLIES_CONSTRUCTED_FRONTIER_A
#print CollatzFrontierA.FRONTIER_A_IFF_HARD_FRONTIER
#print CollatzFrontierA.FRONTIER_A_IFF_NO_POSITIVE_FLOOR
#print CollatzFrontierA.FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
#print CollatzFrontierA.FRONTIER_A_IFF_EXISTS_MAJORANT_CERTIFICATE
#print CollatzFrontierA.FRONTIER_MAJORANT_MAZUR_IMPLIES_COLLATZ
#print CollatzFrontierA.EXISTS_FRONTIER_MAJORANT_CERTIFICATE_IFF_COLLATZ

#print axioms CollatzFrontierA.STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
#print axioms CollatzFrontierA.STEP4_DIRECT_BASIN_UPPER_BOUND
#print axioms CollatzFrontierA.STEP5_COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
#print axioms CollatzFrontierA.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#print axioms CollatzFrontierA.FRONTIER_A_IFF_COLLATZ
#print axioms CollatzFrontierA.CONSTRUCTED_FRONTIER_A_IFF_COLLATZ
#print axioms CollatzFrontierA.COLLATZ_IMPLIES_CONSTRUCTED_FRONTIER_A
#print axioms CollatzFrontierA.FRONTIER_A_IFF_HARD_FRONTIER
#print axioms CollatzFrontierA.FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
#print axioms CollatzFrontierA.FRONTIER_A_IFF_EXISTS_MAJORANT_CERTIFICATE
#print axioms CollatzFrontierA.FRONTIER_MAJORANT_MAZUR_IMPLIES_COLLATZ
#print axioms CollatzFrontierA.EXISTS_FRONTIER_MAJORANT_CERTIFICATE_IFF_COLLATZ
