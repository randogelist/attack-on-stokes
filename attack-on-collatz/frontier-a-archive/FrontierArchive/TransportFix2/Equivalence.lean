import FrontierArchive.Transport.Collatz
import FrontierArchive.TransportFix2.FrontierA

set_option autoImplicit false

/-!
# File 3 — Equivalence and imports

This file imports only the two public files.  Mazur predecessor density remains
an explicit theorem parameter.  No research axiom is introduced.
-/

noncomputable section

namespace CollatzFrontierA

/-- Failure of ordinary Collatz supplies an eligible bad target. -/
theorem STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET
    (hNot : ¬ CollatzProblem.Collatz) :
    ∃ c : ℕ, CollatzProblem.Bad c ∧ c % 3 ≠ 0 := by
  rcases CollatzHypothesisDischarge.NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  exact CollatzHypothesisDischarge.BAD_HAS_ELIGIBLE_TARGET n hn

/-- Core theorem with predecessor density explicit. -/
theorem FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ
    (hFrontier : FrontierA)
    (hMazur : MazurPredecessorDensity) : CollatzProblem.Collatz := by
  classical
  by_contra hNot
  rcases STEP1_COUNTEREXAMPLE_GIVES_ELIGIBLE_BAD_TARGET hNot with
    ⟨c, hc, hc3⟩
  have hDensity : DaggerMazur.PosLowerDensity (CollatzProblem.Predecessor c) :=
    hMazur c hc.1 hc3
  have hFloor := STEP5_BAD_TARGET_FORCES_POSITIVE_LAYER_FLOOR hc hDensity
  rcases hFloor with ⟨δ, hδ, N₀, hFloor⟩
  rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
  have hLarge := hFloor N hN
  linarith

/-- Same theorem, named to emphasize the literature premise. -/
theorem FRONTIER_A_MAZUR_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensity) :
    FrontierA → CollatzProblem.Collatz := by
  intro hFrontier
  exact FRONTIER_A_PLUS_PREDECESSOR_DENSITY_IMPLIES_COLLATZ hFrontier hMazur

/-- The reverse direction is already a theorem of the actual restart profile. -/
theorem COLLATZ_IMPLIES_FRONTIER_A :
    CollatzProblem.Collatz → FrontierA :=
  fun hCollatz => CollatzActualProfile.ACTUAL_FRONTIER_OF_COLLATZ hCollatz

/-- Publication theorem: relative to the precise Mazur statement, actual
Frontier A is equivalent to ordinary Collatz. -/
theorem FRONTIER_A_IFF_COLLATZ : MazurPredecessorDensity →
    (FrontierA ↔ CollatzProblem.Collatz) :=
  fun hMazur =>
    { mp := FRONTIER_A_MAZUR_IMPLIES_COLLATZ hMazur,
      mpr := COLLATZ_IMPLIES_FRONTIER_A }

/-- A geometric transport certificate plus Mazur closes ordinary Collatz. -/
theorem GEOMETRIC_TRANSPORT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensity)
    (cert : GeometricFrontierTransportCertificate) :
    CollatzProblem.Collatz := by
  apply FRONTIER_A_MAZUR_IMPLIES_COLLATZ hMazur
  exact GEOMETRIC_TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A cert

#check CollatzProblem.Collatz
#check CollatzFrontierA.FrontierA
#check CollatzFrontierA.FixedLayerEventuallySmall
#check CollatzFrontierA.UniformGeometricLayerEnvelope
#check CollatzFrontierA.CofinalDeepLayerSmall
#check CollatzFrontierA.LOW_HIGH_COFINAL_TRANSPORT_IMPLIES_FRONTIER_A
#check CollatzFrontierA.LOW_HIGH_TRANSPORT_IMPLIES_FRONTIER_A
#check CollatzFrontierA.GEOMETRIC_TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A
#check CollatzFrontierA.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#check CollatzFrontierA.FRONTIER_A_IFF_COLLATZ

#print axioms CollatzFrontierTransport.FINITE_LOW_LAYERS_EVENTUALLY_SMALL
#print axioms CollatzFrontierTransport.GEOMETRIC_ENVELOPE_GIVES_UNIFORM_DEEP_SMALLNESS
#print axioms CollatzFrontierTransport.LOW_HIGH_COFINAL_TRANSPORT_IMPLIES_ACTUAL_FRONTIER
#print axioms CollatzFrontierTransport.LOW_HIGH_TRANSPORT_IMPLIES_ACTUAL_FRONTIER
#print axioms CollatzFrontierA.GEOMETRIC_TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A
#print axioms CollatzFrontierA.FRONTIER_A_MAZUR_IMPLIES_COLLATZ
#print axioms CollatzFrontierA.FRONTIER_A_IFF_COLLATZ
#print axioms CollatzFrontierA.GEOMETRIC_TRANSPORT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ

end CollatzFrontierA
