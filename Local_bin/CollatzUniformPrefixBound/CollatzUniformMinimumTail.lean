import CollatzReciprocalSummability20Bridge

namespace ConditionalClosure.Reciprocal20

def COLLATZ_UNIFORM_MINIMUM_TAIL : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    PrefixTailBound C (5001 / 100000)

end ConditionalClosure.Reciprocal20
