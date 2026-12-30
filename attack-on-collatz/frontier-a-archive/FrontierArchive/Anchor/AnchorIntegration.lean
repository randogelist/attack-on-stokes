import FrontierArchive.Anchor.FrontierAEquivalenceCore
import FrontierArchive.Anchor.TaoPublic
import FrontierArchive.Anchor.MazurAnchor
import FrontierArchive.Density.FiniteFrontier

namespace CollatzFrontierAIntegrated

open CollatzFrontierAEquivalence

/-!
This file performs the anchor integration that is sound with the currently
available source interfaces.

Literature inputs are instantiated internally:
* Tao: `CollatzTaoLog.TAO_2019_THM31_COLLATZ`.
* Mazur: `MazurAnchor.MAZUR_PREDECESSOR_DENSITY`.

The one remaining explicit bundle is not a research axiom.  It records the
project-specific identification of the frozen abstract FRONTIER-A quantities
with the concrete restart operator Q and bad logarithmic mass.  In particular,
it separates the genuine actual-Q adapter obligation from the already anchored
literature inputs.
-/

/--
Actual-project adapter boundary for FRONTIER A.

`a X k` is intended to be `(Q^k μ̃_X)(dagger)` and `badMass X` is intended
to be `μ_X(B)`.  The fields state exactly what must be proved about those
concrete definitions to instantiate the abstract equivalence theorem.
-/
structure ActualFrontierAAdapters
    (a : ℕ → ℕ → Mass) (badMass : ℕ → Mass) : Prop where
  restart : RestartSupremumIdentity a badMass
  taoFixedDepth :
    CollatzTaoLog.TaoLogAnchor CollatzTaoLog.collatz → FixedDepthZero a
  mazurRigidity :
    CollatzDensity.PredecessorDensity →
      MazurBadMassRigidity CollatzDensity.OrdinaryCollatz badMass
  zeroMass :
    CollatzIffZeroBadMass CollatzDensity.OrdinaryCollatz badMass

/-- The actual Tao literature input is no longer a call-site hypothesis.
`TaoLogAnchor` is structure-valued, hence this is a definition rather than a theorem. -/
noncomputable def ACTUAL_TAO_LOG_ANCHOR :
    CollatzTaoLog.TaoLogAnchor CollatzTaoLog.collatz :=
  CollatzTaoLog.TAO_2019_THM31_COLLATZ

/-- The actual Mazur literature input is no longer a call-site hypothesis. -/
theorem ACTUAL_MAZUR_PREDECESSOR_DENSITY :
    CollatzDensity.PredecessorDensity :=
  MazurAnchor.MAZUR_PREDECESSOR_DENSITY

/--
Existing finite-certificate closure, now instantiated with the actual Mazur
literature anchor rather than receiving predecessor density as a hypothesis.
-/
theorem ACTUAL_MAZUR_COLLATZ_IFF_ARBITRARILY_ACCURATE_CERTIFICATES :
    CollatzDensity.OrdinaryCollatz ↔
      FiniteFrontier.ArbitrarilyAccurateCertificates :=
  FiniteFrontier.conditional_ordinary_equivalence
    ACTUAL_MAZUR_PREDECESSOR_DENSITY

/--
Tao and Mazur are instantiated internally.  Only the actual-Q/measure adapter
bundle remains at the call site.
-/
theorem MAOZUR_COLLATZ_IFF_FRONTIER_A
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (h : ActualFrontierAAdapters a badMass) :
    CollatzDensity.OrdinaryCollatz ↔ FrontierA a := by
  exact collatz_iff_frontierA
    h.restart
    (h.taoFixedDepth ACTUAL_TAO_LOG_ANCHOR)
    (h.mazurRigidity ACTUAL_MAZUR_PREDECESSOR_DENSITY)
    h.zeroMass

/--
The key composition for the finite-search program: after the actual-Q adapter
is supplied, frozen FRONTIER A is equivalent to the already formalized family
of arbitrarily accurate finite certificates.

This theorem does not assert that the certificate family is a bounded finite
search space, nor that one fixed finite witness is complete.  Those stronger
claims require a separate completeness theorem.
-/
theorem FRONTIER_A_IFF_ARBITRARILY_ACCURATE_CERTIFICATES
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (h : ActualFrontierAAdapters a badMass) :
    FrontierA a ↔ FiniteFrontier.ArbitrarilyAccurateCertificates := by
  constructor
  · intro hA
    have hCollatz : CollatzDensity.OrdinaryCollatz :=
      (MAOZUR_COLLATZ_IFF_FRONTIER_A h).mpr hA
    exact ACTUAL_MAZUR_COLLATZ_IFF_ARBITRARILY_ACCURATE_CERTIFICATES.mp hCollatz
  · intro hCert
    have hCollatz : CollatzDensity.OrdinaryCollatz :=
      ACTUAL_MAZUR_COLLATZ_IFF_ARBITRARILY_ACCURATE_CERTIFICATES.mpr hCert
    exact (MAOZUR_COLLATZ_IFF_FRONTIER_A h).mp hCollatz

#print axioms ACTUAL_MAZUR_COLLATZ_IFF_ARBITRARILY_ACCURATE_CERTIFICATES
#print axioms MAOZUR_COLLATZ_IFF_FRONTIER_A
#print axioms FRONTIER_A_IFF_ARBITRARILY_ACCURATE_CERTIFICATES

end CollatzFrontierAIntegrated
