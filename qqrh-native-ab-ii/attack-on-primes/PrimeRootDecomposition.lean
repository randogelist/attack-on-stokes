import PrimeSeedAdmissibility

namespace PrimeSeedAdmissibility

/-- A root has no predecessor under `primeStep` within the odd primes. -/
def IsPrimeRoot (q : ℕ) : Prop :=
  Nat.Prime q ∧ 3 ≤ q ∧
    ¬ ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ primeStep p = q

end PrimeSeedAdmissibility
