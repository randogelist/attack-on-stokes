import FrontierArchive.Profile.HypothesisDischarge

set_option autoImplicit false

/-!
# File 1 — Collatz and the literature input

This file is deliberately the problem/literature side of the package.
It exposes the ordinary Collatz proposition, the fixed-target predecessor
notion, and the single literature declaration used by the final bridge.

No Frontier-A statement is declared here.
-/

noncomputable section

namespace CollatzFile

/-- Ordinary Collatz, exactly as implemented in the internal arithmetic layer. -/
abbrev Collatz : Prop := CollatzBrutalChain.Collatz

/-- The ordinary Collatz step map. -/
abbrev C : ℕ → ℕ := CollatzBrutalChain.C

/-- Iteration of a map. -/
abbrev iterate := CollatzBrutalChain.iterate

/-- `n` eventually reaches 1. -/
abbrev Good (n : ℕ) : Prop := CollatzHypothesisDischarge.Good n

/-- Positive `n` which does not eventually reach 1. -/
abbrev Bad (n : ℕ) : Prop := CollatzHypothesisDischarge.Bad n

/-- `n` is a positive predecessor of the fixed target `c`. -/
abbrev Predecessor (c n : ℕ) : Prop :=
  CollatzHypothesisDischarge.Predecessor c n

/-- Fixed-target positive lower predecessor-density statement. -/
abbrev ActualPredecessorDensity : Prop :=
  CollatzHypothesisDischarge.ActualPredecessorDensity

/--
The sole literature/research declaration in the public three-file surface.
It is intentionally isolated in File 1 so that File 2 can be audited with
zero research axioms.
-/
axiom MAZUR_PREDECESSOR_DENSITY : ActualPredecessorDensity

end CollatzFile
