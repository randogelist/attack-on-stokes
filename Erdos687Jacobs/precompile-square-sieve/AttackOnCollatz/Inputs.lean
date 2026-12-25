import AttackOnCollatz.Definitions

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-!
Every new literature or arithmetic provider is an explicit hypothesis.
None of the predicates below is admitted as a global axiom.
-/

/-- Petojević–Tamura (arXiv:2611.39424v1, 2026), standard shortcut specialization.
The periodic residue realization is recorded separately from the quantitative bound. -/
structure Coalescence2026 : Prop where
  periodic : ∀ t d n : ℕ, 0 < d →
    (¬ balancedMerge t d n ↔ n % (2 ^ t) ∈ badCoalescenceResidues t d)
  estimate : ∃ C : ℝ, 0 < C ∧ ∀ t d : ℕ, 0 < t → 0 < d →
    ((badCoalescenceResidues t d).card : ℝ) / (2 : ℝ)^t ≤
      C * Real.sqrt ((1 + Real.log (2 + (d : ℝ))) / ((t : ℝ) + 1))

/-- Exact source-level identities from the project's HeavyPrefixCount family,
plus elementary iterate bounds to be proved for the literal local map. -/
structure PrefixInput : Prop where
  affine : ∀ t u r : ℕ,
    iterate t (2^t * u + r) = 3^(oddCount t r) * u + iterate t r
  oddCount_periodic : ∀ t n m : ℕ, n % (2^t) = m % (2^t) →
    oddCount t n = oddCount t m
  weighted_moment : ∀ t : ℕ, (∑ r ∈ Finset.range (2^t), 2^(oddCount t r)) = 3^t
  lower : ∀ t n : ℕ, n ≤ 2^t * iterate t n
  upper : ∀ t n : ℕ,
    2^t * iterate t n ≤ 3^(oddCount t n) * (n + 2^t)

/-- Brun–Titchmarsh adapter for arbitrary dyadic residue covers, including
the isolated prime 2. Constants are uniform in the residue cover. -/
def PrimeResidueUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X t : ℕ, 2 ≤ X → (2^t : ℕ)^2 ≤ X →
    ∀ R : Finset ℕ, R ⊆ Finset.range (2^t) →
      (( (primesUpTo X).filter (fun p => p % (2^t) ∈ R)).card : ℝ) /
          ((primesUpTo X).card : ℝ) ≤
        C * ((R.card : ℝ) / (2 : ℝ)^t) + ((primesUpTo X).card : ℝ)⁻¹

/-- Standard prime-count lower bound for normalization and small initial values. -/
def PrimeCountLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 2 ≤ X →
    c * (X : ℝ) / Real.log (2 * (X : ℝ)) ≤ ((primesUpTo X).card : ℝ)

def chebyshevPsi (X : ℕ) : ℝ :=
  ∑ n ∈ starts X, ArithmeticFunction.vonMangoldt n

def chebyshevTheta (X : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo X, Real.log (p : ℝ)

/-- Actual prime short-interval second moment (Selberg-type input).
The RH-to-this-exact-discrete-form adapter is not yet formalized here. -/
def ShortIntervalMeanSquare : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 2 ≤ X → 1 ≤ H → H ≤ X →
    (∑ n ∈ starts X, (chebyshevPsi (n + H) - chebyshevPsi n - (H : ℝ))^2) ≤
      C * ((X : ℝ) * (H : ℝ) * (Real.log (2 * (X : ℝ)))^2 +
        (X : ℝ) * (Real.log (2 * (X : ℝ)))^4)

def PrimeChebyshevError : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    |chebyshevTheta X - (X : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ)))^2

/-- Exact finite sum identities, isolated for elimination by elementary proofs.
No density or asymptotic conclusion is assumed by these identities. -/
structure FiniteReindexing : Prop where
  source : ∀ X H : ℕ, 2 ≤ X → 0 < H → ∀ f : ℕ → ℝ,
    sourceMean X H f = primeMean X f
  window : ∀ X H : ℕ, 2 ≤ X → 0 < H → ∀ f : ℕ → ℝ,
    shiftedMean X H f = ∑ n ∈ starts (X + H), windowMass X H n * f n
  uniform : ∀ X H : ℕ, 2 ≤ X → 0 < H → ∀ f : ℕ → ℝ,
    integerMean X f = ∑ n ∈ starts (X + H), uniformMass X n * f n

/-- Local dynamical estimate, independent of the observable g. -/
def ShiftDisagreementControl : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    disagreement X (windowLength X) ≤ C * rate X

/-- Pure arithmetic smoothing estimate, independent of any Collatz orbit. -/
def PrimeWindowControl : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    windowDefect X (windowLength X) ≤ C * rate X

/-- Open native adapters; these are theorem types, not axiom inhabitants. -/
def DynamicsAdapter : Prop :=
  Coalescence2026 → PrefixInput → PrimeResidueUpper → PrimeCountLower →
    ShiftDisagreementControl

def ArithmeticAdapter : Prop :=
  ShortIntervalMeanSquare → PrimeChebyshevError → PrimeCountLower → PrimeWindowControl

def SelbergFromRH : Prop := RiemannHypothesis → ShortIntervalMeanSquare
def ChebyshevFromRH : Prop := RiemannHypothesis → PrimeChebyshevError

end AttackOnCollatz
