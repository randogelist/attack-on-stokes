import Spine.PAP687.NativeSemiprimeGram
import Spine.PAP687.PrimeOccupancyAdapter
import Spine.PAP687.SignedRamanujanGram

/-!
PAP-687 prelean: signed sparse Gram written entirely in
one-prime and two-prime occupancy data.

The ordered off-diagonal terms and their signs are retained.
The native CRT packet is supplied for every ordered distinct
prime pair.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The diagonal occupancy contribution from D179/R4. -/
def diagonalOccupancyTerm
    (primes : P → ℕ) (S : Finset ℤ)
    (centers : P → ℤ) (eps : P → ℝ) (p : P) : ℝ :=
  eps p ^ 2 *
    ((primeOccupancy (primes p) S (centers p) : ℝ) *
        (1 - 2 / (primes p : ℝ)) +
      (S.card : ℝ) / (primes p : ℝ) ^ 2)

/-- The off-diagonal occupancy contribution from D181/R3/R5. -/
def offDiagonalOccupancyTerm
    (primes : P → ℕ) (S : Finset ℤ)
    (centers : P → ℤ) (eps : P → ℝ)
    (crtCenter : P → P → ℤ) (p q : P) : ℝ :=
  eps p * eps q / ((primes p : ℝ) * (primes q : ℝ)) *
    ((S.card : ℝ)
      - (primes p : ℝ) *
          (primeOccupancy (primes p) S (centers p) : ℝ)
      - (primes q : ℝ) *
          (primeOccupancy (primes q) S (centers q) : ℝ)
      + (primes p : ℝ) * (primes q : ℝ) *
          (primeOccupancy (primes p * primes q) S (crtCenter p q) : ℝ))

/-- Full signed occupancy expansion, with ordered off-diagonal pairs. -/
def signedGramOccupancyExpansion
    (primes : P → ℕ) (S : Finset ℤ)
    (centers : P → ℤ) (eps : P → ℝ)
    (crtCenter : P → P → ℤ) : ℝ :=
  (∑ p : P, diagonalOccupancyTerm primes S centers eps p) +
    ∑ p : P, ∑ q ∈ Finset.univ.erase p,
      offDiagonalOccupancyTerm primes S centers eps crtCenter p q

/-- Certificate connecting each distinct prime pair to its native
CRT center and its four-term occupancy formula. -/
structure PairOccupancyAttachment
    (primes : P → ℕ) (centers : P → ℤ) where
  prime : ∀ p, Nat.Prime (primes p)
  injective : Function.Injective primes
  crt : ∀ p q, p ≠ q,
    NativeSemiprimeCRTData (primes p) (primes q)
  centerP : ∀ p q h, (crt p q h).centerP = centers p
  centerQ : ∀ p q h, (crt p q h).centerQ = centers q
  centerPQ : ∀ p q h,
    nativeCRTIntegerCenter (crt p q h) =
      (crt p q h).center

/-- The complete signed Ramanujan Gram is exactly the finite
occupancy expansion, assuming the pairwise native CRT attachments. -/
theorem signedRamanujanGram_eq_occupancyExpansion
    (primes : P → ℕ) (S : Finset ℤ)
    (centers : P → ℤ) (eps : P → ℝ)
    (A : PairOccupancyAttachment primes centers)
    (crtCenter : P → P → ℤ)
    (hcrt : ∀ p q, p ≠ q,
      crtCenter p q = nativeCRTIntegerCenter (A.crt p q ‹p ≠ q›)) :
    signedRamanujanGram primes S centers eps =
      signedGramOccupancyExpansion primes S centers eps crtCenter := by
  classical
  rw [signedRamanujanGram_eq_diag_add_offdiag]
  unfold signedRamanujanDiagonal signedRamanujanOffDiagonal
    signedGramOccupancyExpansion diagonalOccupancyTerm
    offDiagonalOccupancyTerm normalizedRamanujanGramEntry
  constructor
  · apply Finset.sum_congr rfl
    intro p hp
    rw [primePairGram_diag_eq_occupancy (primes p)
      (A.prime p).one_le S (centers p)]
    ring
  · apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have hpq : p ≠ q := by
      exact (Finset.mem_erase.mp hq).1
    let C := A.crt p q hpq
    have hentry := native_primePairGram_offdiag_occupancy C S
    rw [A.centerP p q hpq, A.centerQ p q hpq,
      hcrt p q hpq] at hentry
    simpa [C, offDiagonalOccupancyTerm, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using hentry

end Erdos687Jacobs.Spine.PAP687
