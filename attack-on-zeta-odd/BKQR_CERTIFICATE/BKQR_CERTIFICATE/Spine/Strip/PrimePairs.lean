import BKQR_CERTIFICATE.Spine.Strip.Core
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The BKQR prime-pair definition

An index `k`, `n` or `j` here represents the paper's positive integer
`k + 1`, `n + 1` or `j + 1`. The bound `X` on primes is inclusive.
The numerical value at a cutoff with zero mass has no effect on a limit.
-/

noncomputable section

open Filter
open scoped Topology

namespace BKQ.Certificate.Strip

/-- For primes, the divisibility test is equivalent to p ≡ 1 modulo (j+1)!. -/
def primeWindow (j X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter fun p =>
    p.Prime ∧ (j + 1).factorial ∣ p - 1

def primeWeight (k p : ℕ) : ℝ :=
  1 - 1 / (oddOrder k : ℝ) ^ (5 * padicValNat (oddOrder k) (p - 1))

/-- The endpoint m = p is excluded from the harmonic sum. -/
def primePhase (k p : ℕ) : ℝ :=
  (p : ℝ) ^ (3 * (k + 1) - 1) * ((p : ℝ) - 1) *
    ∑ m ∈ Finset.Ico 1 p, 1 / (m : ℝ) ^ oddOrder k

/-- Integer distance from x is |x − round x|. The zeroth power is constant 1. -/
def pairKernel (n : ℕ) (x : ℝ) : ℝ :=
  (1 - 2 * |x - (round x : ℝ)|) ^ n

def pairMass (k j X : ℕ) : ℝ :=
  ∑ p ∈ primeWindow j X, primeWeight k p

/-- Both sums run over the same finite set, so diagonal pairs are included. -/
def pairAverage (k n j X : ℕ) : ℝ :=
  (∑ p ∈ primeWindow j X, ∑ q ∈ primeWindow j X,
    primeWeight k p * primeWeight k q *
      pairKernel n (primePhase k p - primePhase k q)) / pairMass k j X ^ 2

/-- Take X to infinity for each fixed j before letting j tend to infinity.
There is no arithmetic evaluation of the coefficient in this definition. -/
def PairLaw (coeff : ℕ → ℕ → ℝ) : Prop :=
  (∀ k j : ℕ, ∀ᶠ X in atTop, 0 < pairMass k j X) ∧
  ∀ k n : ℕ, ∃ row : ℕ → ℝ,
    (∀ j, Tendsto (pairAverage k n j) atTop (𝓝 (row j))) ∧
    Tendsto row atTop (𝓝 (coeff k n))

end BKQ.Certificate.Strip
end
