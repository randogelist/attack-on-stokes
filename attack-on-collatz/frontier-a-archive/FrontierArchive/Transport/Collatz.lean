import FrontierArchive.Profile.HypothesisDischarge

set_option autoImplicit false

/-!
# File 1 — Collatz

Only the ordinary Collatz problem and the exact fixed-target predecessor-density
statement used from the literature.  No literature theorem is postulated here:
the density statement remains an explicit theorem parameter in File 3.
-/

noncomputable section

namespace CollatzProblem

abbrev C : ℕ → ℕ := CollatzBrutalChain.C
abbrev iterate := CollatzBrutalChain.iterate
abbrev Collatz : Prop := CollatzBrutalChain.Collatz
abbrev Good (n : ℕ) : Prop := CollatzHypothesisDischarge.Good n
abbrev Bad (n : ℕ) : Prop := CollatzHypothesisDischarge.Bad n
abbrev Predecessor (c n : ℕ) : Prop := CollatzHypothesisDischarge.Predecessor c n
abbrev MazurPredecessorDensity : Prop :=
  CollatzHypothesisDischarge.ActualPredecessorDensity

end CollatzProblem
