import Spine.PAP687.PrimePairRamanujanGram
import Spine.PAP687.SemiprimeCRTAdapter

/-!
PAP-687 prelean: exact signed Ramanujan Gram for the sparse
one-residue-per-prime adjoint vector.

The signs are retained in the double sum. Diagonal and
off-diagonal entries are exposed separately for the D177
operator comparison.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Sparse real Ramanujan adjoint vector. -/
def sparseRamanujanAdjoint
    (P : Type*) [Fintype P]
    (b : P → ℤ) (eps : P → ℝ) (n : ℤ) : ℝ :=
  ∑ p : P, eps p * normalizedPrimeColumn (primeIndex p) (b p) n
where
  primeIndex : P → ℕ := fun _ => 0

/-- Prime-pair Gram entry for normalized Ramanujan columns. -/
def normalizedRamanujanGramEntry
    (p q : ℕ) (bp bq : ℤ) (S : Finset ℤ) : ℝ :=
  ∑ n ∈ S,
    normalizedPrimeColumn p bp n * normalizedPrimeColumn q bq n

/-- Full signed quadratic form, retaining every ordered prime pair. -/
def signedRamanujanGram
    {P : Type*} (primes : P → ℕ) (S : Finset ℤ)
    (b : P → ℤ) (eps : P → ℝ) : ℝ :=
  ∑ p : P, ∑ q : P,
    eps p * eps q *
      normalizedRamanujanGramEntry
        (primes p) (primes q) (b p) (b q) S

/-- Exact diagonal contribution to the signed Gram. -/
def signedRamanujanDiagonal
    {P : Type*} [Fintype P]
    (primes : P → ℕ) (S : Finset ℤ)
    (b : P → ℤ) (eps : P → ℝ) : ℝ :=
  ∑ p : P,
    eps p ^ 2 *
      normalizedRamanujanGramEntry
        (primes p) (primes p) (b p) (b p) S

/-- Exact off-diagonal contribution, with p≠q retained. -/
def signedRamanujanOffDiagonal
    {P : Type*} [Fintype P] [DecidableEq P]
    (primes : P → ℕ) (S : Finset ℤ)
    (b : P → ℤ) (eps : P → ℝ) : ℝ :=
  ∑ p : P, ∑ q ∈ Finset.univ.erase p,
    eps p * eps q *
      normalizedRamanujanGramEntry
        (primes p) (primes q) (b p) (b q) S

/-- Exact decomposition of the signed quadratic form into its
diagonal and ordered off-diagonal parts. -/
theorem signedRamanujanGram_eq_diag_add_offdiag
    {P : Type*} [Fintype P] [DecidableEq P]
    (primes : P → ℕ) (S : Finset ℤ)
    (b : P → ℤ) (eps : P → ℝ) :
    signedRamanujanGram primes S b eps =
      signedRamanujanDiagonal primes S b eps +
        signedRamanujanOffDiagonal primes S b eps := by
  classical
  unfold signedRamanujanGram signedRamanujanDiagonal
    signedRamanujanOffDiagonal
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.add_sum_erase Finset.univ (Finset.mem_univ p)]
  simp [normalizedRamanujanGramEntry, mul_assoc]

end Erdos687Jacobs.Spine.PAP687
