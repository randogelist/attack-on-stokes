import FrontierArchive.Profile.DirectBasinClosure

set_option autoImplicit false

noncomputable section
namespace CollatzMazurLiterature

/-- Sole literature/research declaration in this package: Mazur's
fixed-target positive lower predecessor-density result, bound to the actual
ordinary-Collatz predecessor predicate. -/
axiom MAZUR_2026_PREDECESSOR_DENSITY :
  CollatzHypothesisDischarge.ActualPredecessorDensity

end CollatzMazurLiterature
