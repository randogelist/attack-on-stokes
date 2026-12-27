import Erdos203.Spine.FiniteTests

/-!
Erdős #203 (Hitman #65). Independent formulation and equivalences for the type of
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

/-- The parts of p - 1 coprime to six omit at least one admissible integer. -/
theorem statement_iff_prime_image :
    Statement ↔ ∃ m : ℕ, m.Coprime 6 ∧ ∀ p : ℕ, p.Prime → core6 (p - 1) ≠ m := by
  rw [statement_iff_exists_witness]
  exact exists_congr isWitness_iff_omitted

private theorem statement_iff_bounded : Statement ↔ ∃ M : ℕ, ∃ m ≤ M, IsWitness m := by
  rw [statement_iff_exists_witness]
  constructor
  · rintro ⟨m, hw⟩
    exact ⟨m, m, Nat.le_refl _, hw⟩
  · rintro ⟨_, m, _, hw⟩
    exact ⟨m, hw⟩

/-- A fixed finite search range has a survivor at every prime cutoff. -/
theorem statement_iff_primeTest :
    Statement ↔ ∃ M : ℕ, ∀ B : ℕ, primeTest M B = true := by
  rw [statement_iff_bounded]
  exact exists_congr bounded_iff_primeTest

/-- Every finite exponent box admits a factor certificate with uniformly bounded base. -/
theorem statement_iff_boxes :
    Statement ↔ ∃ M : ℕ, ∀ N : ℕ, ∃ m ≤ M, CoveredBox m N := by
  rw [statement_iff_bounded]
  exact exists_congr bounded_iff_boxes

end Erdos203

#check Erdos203.statement_iff_prime_image
#check Erdos203.statement_iff_primeTest
#check Erdos203.statement_iff_boxes
