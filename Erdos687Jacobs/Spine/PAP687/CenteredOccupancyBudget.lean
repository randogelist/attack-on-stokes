import Spine.PAP687.CenteredOccupancyExpansion

/-!
PAP-687 prelean: explicit absolute budget for the centered
occupancy remainder.

This is the quantitative reduction after D301: it isolates the
one-prime marginal errors and the two-prime joint CRT errors.
No cancellation between signed selector terms is assumed.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Absolute diagonal error contribution. -/
def centeredDiagonalAbsoluteTerm
    (p : ℕ) (S : Finset ℤ) (b : ℤ) (eps : ℝ) : ℝ :=
  |eps ^ 2 *
    primeOccupancyDeviation p S b * (1 - 2 / (p : ℝ))|

/-- Absolute ordered off-diagonal error contribution. -/
def centeredOffDiagonalAbsoluteTerm
    (p q : ℕ) (S : Finset ℤ) (bp bq bpq : ℤ)
    (epsP epsQ : ℝ) : ℝ :=
  |epsP * epsQ *
    (semiprimeOccupancyDeviation p q S bpq
      - primeOccupancyDeviation p S bp / (q : ℝ)
      - primeOccupancyDeviation q S bq / (p : ℝ))|

/-- Fully explicit absolute budget, retaining ordered pairs. -/
def centeredSparseGramAbsoluteBudget
    {P : Type*} [Fintype P] [DecidableEq P]
    (primes : P → ℕ) (S : Finset ℤ)
    (centers : P → ℤ) (eps : P → ℝ)
    (crtCenter : P → P → ℤ) : ℝ :=
  (∑ p : P,
    centeredDiagonalAbsoluteTerm (primes p) S
      (centers p) (eps p)) +
  ∑ p : P, ∑ q ∈ Finset.univ.erase p,
    centeredOffDiagonalAbsoluteTerm
      (primes p) (primes q) S
      (centers p) (centers q) (crtCenter p q)
      (eps p) (eps q)

/-- Triangle bound for the complete centered occupancy remainder.
This bound makes no sign or cancellation assumption. -/
theorem centeredSparseGramRemainder_abs_le
    {P : Type*} [Fintype P] [DecidableEq P]
    (primes : P → ℕ) (S : Finset ℤ)
    (centers : P → ℤ) (eps : P → ℝ)
    (crtCenter : P → P → ℤ) :
    |centeredSparseGramRemainder primes S centers eps crtCenter| ≤
      centeredSparseGramAbsoluteBudget primes S centers eps crtCenter := by
  classical
  unfold centeredSparseGramRemainder centeredSparseGramAbsoluteBudget
    centeredDiagonalAbsoluteTerm centeredOffDiagonalAbsoluteTerm
  calc
    |(∑ p : P,
        eps p ^ 2 * primeOccupancyDeviation (primes p) S (centers p) *
          (1 - 2 / (primes p : ℝ))) +
      ∑ p : P, ∑ q ∈ Finset.univ.erase p,
        eps p * eps q *
          (semiprimeOccupancyDeviation (primes p) (primes q)
              S (crtCenter p q)
            - primeOccupancyDeviation (primes p) S (centers p) /
                (primes q : ℝ)
            - primeOccupancyDeviation (primes q) S (centers q) /
                (primes p : ℝ))|
      ≤
      |∑ p : P,
        eps p ^ 2 * primeOccupancyDeviation (primes p) S (centers p) *
          (1 - 2 / (primes p : ℝ))| +
      |∑ p : P, ∑ q ∈ Finset.univ.erase p,
        eps p * eps q *
          (semiprimeOccupancyDeviation (primes p) (primes q)
              S (crtCenter p q)
            - primeOccupancyDeviation (primes p) S (centers p) /
                (primes q : ℝ)
            - primeOccupancyDeviation (primes q) S (centers q) /
                (primes p : ℝ))| := abs_add _ _
    _ ≤
      (∑ p : P,
        |eps p ^ 2 * primeOccupancyDeviation (primes p) S (centers p) *
          (1 - 2 / (primes p : ℝ))|) +
      ∑ p : P, ∑ q ∈ Finset.univ.erase p,
        |eps p * eps q *
          (semiprimeOccupancyDeviation (primes p) (primes q)
              S (crtCenter p q)
            - primeOccupancyDeviation (primes p) S (centers p) /
                (primes q : ℝ)
            - primeOccupancyDeviation (primes q) S (centers q) /
                (primes p : ℝ))| := by
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · exact Finset.abs_sum_le_sum_abs _ _
  _ = centeredSparseGramAbsoluteBudget primes S centers eps crtCenter := rfl

end Erdos687Jacobs.Spine.PAP687
