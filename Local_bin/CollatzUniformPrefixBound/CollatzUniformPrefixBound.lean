import CollatzReciprocalSummability20Bridge

namespace ConditionalClosure.Reciprocal20

def COLLATZ_UNIFORM_PREFIX_BOUND : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    PrefixTailBound C (5001 / 100000)

end ConditionalClosure.Reciprocal20
