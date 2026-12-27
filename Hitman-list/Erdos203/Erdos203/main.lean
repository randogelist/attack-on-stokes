import Erdos203.Spine.Witness

/-!
Erdős #203 (Hitman #65). Independent statement check for the type of
`Erdos203.erdos_203` in FormalConjectures/ErdosProblems/203.lean at
google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53.
The upstream theorem is neither imported nor assumed.
-/

set_option autoImplicit false

namespace Erdos203

/-- Erdős problem 203. The existence of such an m is open in this package. -/
def Statement : Prop :=
  ∃ m : ℕ, m.Coprime 6 ∧ ∀ k l : ℕ, ¬ (2 ^ k * 3 ^ l * m + 1).Prime

/-- The witness interface has exactly the quantifiers and predicates of the question. -/
theorem statement_iff_exists_witness : Statement ↔ ∃ m : ℕ, IsWitness m :=
  Iff.rfl

end Erdos203

#print Erdos203.Statement
