import FrontierArchive.ThreeFileNamed.File1_Collatz
import FrontierArchive.ThreeFileNamed.File2_FrontierA

set_option autoImplicit false

/-!
# File 3 — Frontier A / Collatz bridge

This file imports only the two public files.

Logical structure:

  Frontier A + fixed-target predecessor density -> Collatz
  Collatz -> Frontier A

and hence, after binding the predecessor-density input to the isolated Mazur
literature declaration in File 1:

  Frontier A <-> Collatz.
-/

noncomputable section

namespace CollatzFrontierEquivalence

open CollatzFile
open FrontierAFile

/-- Step 1: a failure of ordinary Collatz supplies an eligible bad target. -/
theorem STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
    (hNot : ¬ Collatz) :
    ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  rcases CollatzHypothesisDischarge.NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  exact CollatzHypothesisDischarge.BAD_HAS_ELIGIBLE_TARGET n hn

/-- Step 2: the fixed-target density input applies to that target. -/
theorem STEP2_PREDECESSOR_DENSITY_AT_BAD_TARGET
    (hPred : ActualPredecessorDensity)
    {c : ℕ} (hc : Bad c) (hc3 : c % 3 ≠ 0) :
    DaggerMazur.PosLowerDensity (Predecessor c) :=
  hPred c hc.1 hc3

/-- Core theorem with the literature fact kept as an explicit premise.
This theorem itself contains no research axiom. -/
theorem FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
    (hFrontier : FrontierA)
    (hPred : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNot
  rcases STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET hNot with
    ⟨c, hc, hc3⟩
  have hDensity : DaggerMazur.PosLowerDensity (Predecessor c) :=
    STEP2_PREDECESSOR_DENSITY_AT_BAD_TARGET hPred hc hc3
  have hFloor := BAD_TARGET_FORCES_POSITIVE_LAYER_FLOOR hc hDensity
  exact FRONTIER_A_KILLS_POSITIVE_LAYER_FLOOR hFrontier hFloor

/-- Reverse implication, derived from the actual restart profile. -/
theorem COLLATZ_IMPLIES_FRONTIER_A : Collatz → FrontierA := by
  exact CollatzActualProfile.ACTUAL_FRONTIER_OF_COLLATZ

/-- Relative equivalence before selecting any literature implementation of
fixed-target predecessor density. -/
theorem FRONTIER_A_IFF_COLLATZ_RELATIVE_TO_PREDECESSOR_DENSITY
    (hPred : ActualPredecessorDensity) : FrontierA ↔ Collatz := by
  constructor
  · intro hFrontier
    exact FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ hFrontier hPred
  · exact COLLATZ_IMPLIES_FRONTIER_A

/-- Mazur-bound implication.  Its dependency audit should expose exactly the
single File-1 research declaration in addition to standard Lean axioms. -/
theorem FRONTIER_A_MAZUR_IMPLIES_COLLATZ
    (hFrontier : FrontierA) : Collatz := by
  exact FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
    hFrontier MAZUR_PREDECESSOR_DENSITY

/-- Publication-facing equivalence. -/
theorem FRONTIER_A_MAZUR_IFF_COLLATZ : FrontierA ↔ Collatz := by
  exact FRONTIER_A_IFF_COLLATZ_RELATIVE_TO_PREDECESSOR_DENSITY
    MAZUR_PREDECESSOR_DENSITY

/-- Certificate version of the same bridge. -/
theorem FRONTIER_A_MAJORANT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ
    (cert : FrontierMajorantCertificate) : Collatz := by
  exact FRONTIER_A_MAZUR_IMPLIES_COLLATZ
    (FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A cert)

#check CollatzFile.Collatz
#check FrontierAFile.FrontierA
#check CollatzFrontierEquivalence.FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
#check CollatzFrontierEquivalence.FRONTIER_A_IFF_COLLATZ_RELATIVE_TO_PREDECESSOR_DENSITY
#check CollatzFrontierEquivalence.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#check CollatzFrontierEquivalence.FRONTIER_A_MAZUR_IFF_COLLATZ
#check CollatzFrontierEquivalence.FRONTIER_A_MAJORANT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ

#print axioms FrontierAFile.DIRECT_BASIN_BOUND
#print axioms FrontierAFile.BAD_TARGET_FORCES_POSITIVE_LAYER_FLOOR
#print axioms FrontierAFile.FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_FRONTIER_A
#print axioms CollatzFrontierEquivalence.FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
#print axioms CollatzFrontierEquivalence.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#print axioms CollatzFrontierEquivalence.FRONTIER_A_MAZUR_IFF_COLLATZ
#print axioms CollatzFrontierEquivalence.FRONTIER_A_MAJORANT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ

end CollatzFrontierEquivalence
