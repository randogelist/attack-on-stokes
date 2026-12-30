import Mathlib
import LogMass

namespace ConditionalClosure

def Exceptional20 (n : ℕ) : Prop :=
  2 ≤ n ∧
  OrbitTail ⌊(Real.log (n : ℝ)) ^ 20⌋₊ n

def COLLATZ_RECIPROCAL_SUMMABILITY_20 : Prop :=
  ∃ K : ℝ, ∀ X : ℕ,
    logWeight Exceptional20 X ≤ K

end ConditionalClosure
