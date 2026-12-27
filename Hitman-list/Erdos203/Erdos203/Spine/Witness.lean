import Mathlib.Data.Nat.Prime.Defs

set_option autoImplicit false

namespace Erdos203

/-- A witness must work for all exponent pairs, including zero in either position. -/
def IsWitness (m : ℕ) : Prop :=
  Nat.Coprime m 6 ∧ ∀ k l : ℕ, ¬ Nat.Prime (2 ^ k * 3 ^ l * m + 1)

end Erdos203
