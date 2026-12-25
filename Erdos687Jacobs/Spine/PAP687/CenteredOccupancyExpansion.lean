import Spine.PAP687.SignedGramOccupancy

/-!
PAP-687 prelean: center every one-prime and semiprime occupancy
at its exact full-box density.

This exposes the true D185 remainder. The full-box main term is
diagonal in the prime selector; all off-diagonal terms are
centered joint-occupancy correlations.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- One-prime occupancy discrepancy from the uniform density N/p. -/
def primeOccupancyDeviation
    (p : ℕ) (S : Finset ℤ) (b : ℤ) : ℝ :=
  (primeOccupancy p S b : ℝ) - (S.card : ℝ) / (p : ℝ)

/-- Semiprime occupancy discrepancy from the uniform density N/(pq). -/
def semiprimeOccupancyDeviation
    (p q : ℕ) (S : Finset ℤ) (b : ℤ) : ℝ :=
  (primeOccupancy (p * q) S b : ℝ) -
    (S.card : ℝ) / ((p : ℝ) * (q : ℝ))

/-- The diagonal Gram entry is its full-box main plus its
one-prime occupancy discrepancy. -/
theorem diagonalOccupancyTerm_centered
    (p : ℕ) (hp : 0 < p) (S : Finset ℤ)
    (b : ℤ) (eps : ℝ) :
    eps ^ 2 *
      ((primeOccupancy p S b : ℝ) * (1 - 2 / (p : ℝ)) +
        (S.card : ℝ) / (p : ℝ) ^ 2)
    =
    eps ^ 2 *
      ((S.card : ℝ) * ((p : ℝ) - 1) / (p : ℝ) ^ 2 +
        primeOccupancyDeviation p S b * (1 - 2 / (p : ℝ))) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold primeOccupancyDeviation
  field_simp [hp0]
  ring

/-- The off-diagonal four-term occupancy bracket is exactly
pq times the centered joint discrepancy, minus the two marginal
discrepancies with their respective factors. -/
theorem offDiagonalOccupancyTerm_centered
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (S : Finset ℤ) (bp bq bpq : ℤ) (epsP epsQ : ℝ) :
    epsP * epsQ / ((p : ℝ) * (q : ℝ)) *
      ((S.card : ℝ)
        - (p : ℝ) * (primeOccupancy p S bp : ℝ)
        - (q : ℝ) * (primeOccupancy q S bq : ℝ)
        + (p : ℝ) * (q : ℝ) *
            (primeOccupancy (p * q) S bpq : ℝ))
    =
    epsP * epsQ *
      (semiprimeOccupancyDeviation p q S bpq
        - primeOccupancyDeviation p S bp / (q : ℝ)
        - primeOccupancyDeviation q S bq / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold semiprimeOccupancyDeviation primeOccupancyDeviation
  field_simp [hp0, hq0]
  ring

/-- The full-box diagonal main term for one normalized prime
Ramanujan column. -/
def primeDiagonalFullBoxMain
    (p : ℕ) (S : Finset ℤ) (eps : ℝ) : ℝ :=
  eps ^ 2 * (S.card : ℝ) *
    ((p : ℝ) - 1) / (p : ℝ) ^ 2

/-- The complete centered occupancy remainder of the sparse Gram. -/
def centeredSparseGramRemainder
    {P : Type*} [Fintype P] [DecidableEq P]
    (primes : P → ℕ) (S : Finset ℤ)
    (centers : P → ℤ) (eps : P → ℝ)
    (crtCenter : P → P → ℤ) : ℝ :=
  (∑ p : P,
    eps p ^ 2 *
      primeOccupancyDeviation (primes p) S (centers p) *
        (1 - 2 / (primes p : ℝ))) +
  ∑ p : P, ∑ q ∈ Finset.univ.erase p,
    eps p * eps q *
      (semiprimeOccupancyDeviation (primes p) (primes q)
          S (crtCenter p q)
        - primeOccupancyDeviation (primes p) S (centers p) /
            (primes q : ℝ)
        - primeOccupancyDeviation (primes q) S (centers q) /
            (primes p : ℝ))

/-- Full-box main of the sparse Gram: distinct prime columns are
orthogonal in the complete residue average. -/
def sparseGramFullBoxMain
    {P : Type*} [Fintype P]
    (primes : P → ℕ) (S : Finset ℤ)
    (eps : P → ℝ) : ℝ :=
  ∑ p : P, primeDiagonalFullBoxMain (primes p) S (eps p)


/-- The signed occupancy expansion is exactly its diagonal
full-box main plus the centered one-prime/semiprime remainder. -/
theorem signedGramOccupancyExpansion_eq_main_add_centered
    {P : Type*} [Fintype P] [DecidableEq P]
    (primes : P → ℕ) (hprime : ∀ p, 0 < primes p)
    (S : Finset ℤ) (centers : P → ℤ) (eps : P → ℝ)
    (crtCenter : P → P → ℤ) :
    signedGramOccupancyExpansion primes S centers eps crtCenter =
      sparseGramFullBoxMain primes S eps +
        centeredSparseGramRemainder primes S centers eps crtCenter := by
  classical
  unfold signedGramOccupancyExpansion sparseGramFullBoxMain
    centeredSparseGramRemainder primeDiagonalFullBoxMain
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [diagonalOccupancyTerm_centered (primes p) (hprime p)
      S (centers p) (eps p)]
  · apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have hpq : p ≠ q := (Finset.mem_erase.mp hq).1
    rw [offDiagonalOccupancyTerm_centered
      (primes p) (primes q) (hprime p) (hprime q)
      S (centers p) (centers q) (crtCenter p q)
      (eps p) (eps q)]


end Erdos687Jacobs.Spine.PAP687
