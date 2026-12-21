import Mathlib.NumberTheory.LSeries.RiemannZeta
import PrimeRootDecomposition

open PrimeSeedAdmissibility

namespace QQRHPrimeRootArithmetic

/- K denotes the specific integer score defined in §04 of
   QQRH_PRIME_ROOT_ARITHMETIC_B-TIER.txt,
   extended by zero for m < 1024. -/

def PrimeRootJump14 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ i : ℕ,
      n ≤ i ∧
      i < n + primeChain 5 (n - 2) + 27 ∧
      14 * primeChain 5 i + 1 ≤ primeChain 5 (i + 1)

def PrimeRootJump14Infinite : Prop :=
  ∀ N : ℕ, ∃ n ≥ N,
    14 * primeChain 5 n + 1 ≤ primeChain 5 (n + 1)

def PrimeRootFactor16 (K : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ n ≥ L,
    1024 ≤ primeChain 5 n ∧
    K (primeChain 5 (n + 1)) ≤ 16 * K (primeChain 5 n)

def PrimeRootArithmeticBX (K : ℕ → ℕ) : Prop :=
  PrimeRootJump14 ∧
  PrimeRootJump14Infinite ∧
  (PrimeRootFactor16 K ↔ _root_.RiemannHypothesis)

def PrimeRootArithmeticWX (K : ℕ → ℕ) : Prop :=
  PrimeRootFactor16 K

def QQRH_PRIME_ROOT_ARITHMETIC_ENDPOINT
    (K : ℕ → ℕ) : Prop :=
  PrimeRootArithmeticBX K ∧
  PrimeRootArithmeticWX K

abbrev CX_this (K : ℕ → ℕ) : Prop :=
  QQRH_PRIME_ROOT_ARITHMETIC_ENDPOINT K

end QQRHPrimeRootArithmetic
