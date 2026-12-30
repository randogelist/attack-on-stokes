import FrontierArchive.Developed.DevelopedEquivalence

set_option autoImplicit false

/-!
Optional external-literature binding, excluded from the core audit.

Lech Mazur, Positive Lower Density of Collatz Predecessors,
manuscript v1.0, 2026-09-06, Theorem 1.1.
https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/

The author's public interface states positive lower natural density of
distinct positive predecessors below X for each fixed c > 0 with 3 not
dividing c, under the ordinary map and zero-or-more steps. This matches
ActualPredecessorDensity at the mathematical level. Constants depend on c.

This module does not import the external implementation. The following
declaration is an explicit external assumption, not a local derivation.
Main.lean imports only the hypothesis-parametric core. LiteratureMain.lean
audits the additional dependence separately.
-/

namespace CollatzDevelopedLiterature

axiom MAZUR_PREDECESSOR_DENSITY :
  CollatzHypothesisDischarge.ActualPredecessorDensity

theorem FRONTIER_A_IFF_COLLATZ :
    CollatzActualProfile.ActualFrontier ↔ CollatzBrutalChain.Collatz :=
  CollatzDevelopedEquivalence.MAZUR_IMPLIES_FRONTIER_IFF_COLLATZ
    MAZUR_PREDECESSOR_DENSITY

theorem HARD_FRONTIER_IFF_COLLATZ :
    CollatzHardFrontier.HardFrontier ↔ CollatzBrutalChain.Collatz :=
  CollatzDevelopedEquivalence.MAZUR_IMPLIES_HARD_FRONTIER_IFF_COLLATZ
    MAZUR_PREDECESSOR_DENSITY

theorem FRONTIER_A_IMPLIES_COLLATZ
    (hFrontier : CollatzActualProfile.ActualFrontier) :
    CollatzBrutalChain.Collatz :=
  FRONTIER_A_IFF_COLLATZ.mp hFrontier

end CollatzDevelopedLiterature
