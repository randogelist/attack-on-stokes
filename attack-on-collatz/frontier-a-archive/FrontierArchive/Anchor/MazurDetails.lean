import FrontierArchive.Density.CollatzDensity

namespace MazurDetails

/-!
# Mazur predecessor-density literature anchor

Reference:
  Lech Mazur, "Positive Lower Density of Collatz Predecessors",
  manuscript dated 2026-09-06.

Pinned public formal-source provenance supplied for the project:
  positive-lower-density-collatz-predecessors-v1.1-source.zip
  SHA256 55ceb4df0cca17ae728dc65b30bf5077000e1b47f2dc322454eea9f637ac75b3
  companion source commit c290ac229b379d2b51026d3e86140496870d6f39

Supporting source provenance:
  positive-density-log-time-collatz-v2.1-source.zip
  SHA256 23f5cac4d66e696401144658752cf180a13ce70373a122f00693e1e1fe969c1f
  support revision 830b9d3f38f2a8da8cd921bf6a9310dd69336fd0

This package is intentionally a literature anchor, not a re-verification of the
upstream formal development under Lean 4.33.0.  The sole research input below
is exactly the interface required by the MAOZUR closure chain.
-/

/--
Mazur 2026 predecessor-density input, exposed at the exact MAOZUR interface.
-/
axiom MAZUR_2026_PREDECESSOR_DENSITY :
  CollatzDensity.PredecessorDensity

end MazurDetails
