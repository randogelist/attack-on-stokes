import AttackOnCollatz.CertificateSpine

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz
namespace Certificate

/-- A finite-state majorant for the unsupported-prime defect.

`defect i` means that state `i` still carries an unresolved prime-descent
obstruction. Every unresolved state must produce an unresolved predecessor of
strictly smaller natural rank. Since the state space is finite and the rank is
natural-valued, no defect state can exist.

The `captures` field is the only bridge from actual primes to the finite state
system. A later executable certificate may discharge `decreases`, `propagates`,
and `captures` by finite tables plus a coverage theorem. -/
structure PrimeDefectMajorant (k : ℕ) where
  state : ℕ → Fin k
  rank : Fin k → ℕ
  predecessors : Fin k → Finset (Fin k)
  defect : Fin k → Prop
  decreases :
    ∀ i j, j ∈ predecessors i → rank j < rank i
  propagates :
    ∀ i, defect i → ∃ j, j ∈ predecessors i ∧ defect j
  captures :
    ∀ p : ℕ, Nat.Prime p → 2 < p →
      ¬ Nonempty (PrimeDescentCert p) →
      defect (state p)

/-- A strictly ranked finite defect system has no inhabited defect state. -/
theorem PrimeDefectMajorant.noDefect {k : ℕ}
    (majorant : PrimeDefectMajorant k) :
    ∀ i, ¬ majorant.defect i := by
  intro i
  generalize hr : majorant.rank i = r
  induction r using Nat.strong_induction_on generalizing i with
  | h r ih =>
      intro hi
      obtain ⟨j, hjmem, hjdef⟩ := majorant.propagates i hi
      have hlt : majorant.rank j < r := by
        simpa [hr] using majorant.decreases i j hjmem
      exact ih (majorant.rank j) hlt j rfl hjdef

/-- Elimination of every finite defect state supplies an actual strict
smaller-prime coalescence witness for each prime above two. -/
theorem PrimeDefectMajorant.descentNonempty {k : ℕ}
    (majorant : PrimeDefectMajorant k) (p : ℕ)
    (hp : Nat.Prime p) (htwo : 2 < p) :
    Nonempty (PrimeDescentCert p) := by
  classical
  by_contra hnone
  exact
    (majorant.noDefect (majorant.state p))
      (majorant.captures p hp htwo hnone)

/-- The proof-carrying finite majorant is converted into the generator expected
by the original certificate spine. The choice is applied only after existence
has been proved from the finite ranked system. -/
noncomputable def PrimeDefectMajorant.toPrimeDescentGenerator {k : ℕ}
    (majorant : PrimeDefectMajorant k) : PrimeDescentGenerator :=
  fun p hp htwo =>
    Classical.choice (majorant.descentNonempty p hp htwo)

end Certificate

/-- Prime-defect finite-state closure plugged into the existing basin-prime
certificate kernel. -/
theorem COLLATZ_FROM_BASIN_PRIMES_AND_PRIME_DEFECT_MAJORANT
    {k : ℕ}
    (basin : Certificate.BasinPrimeGenerator)
    (majorant : Certificate.PrimeDefectMajorant k) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_BASIN_PRIMES_AND_STRICT_PRIME_DESCENT basin
    majorant.toPrimeDescentGenerator

end AttackOnCollatz
