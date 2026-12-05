import Mathlib

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- The literal shortcut Collatz map, extended to zero for residue representatives. -/
def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def iterate : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => iterate t (step n)

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => (if n % 2 = 1 then 1 else 0) + oddCount t (step n)

/-- Minimum of the actual infinite forward orbit, not a bounded-time simulation. -/
def orbitMinimum (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∃ t : ℕ, iterate t n = k from ⟨n, 0, rfl⟩)

def starts (X : ℕ) : Finset ℕ := Finset.Icc 1 X

def primesUpTo (X : ℕ) : Finset ℕ :=
  (starts X).filter Nat.Prime

def integerMean (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (X : ℝ)⁻¹ * ∑ n ∈ starts X, f n

def primeMean (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((primesUpTo X).card : ℝ)⁻¹ * ∑ p ∈ primesUpTo X, f p

def integerMinimumMass (X k : ℕ) : ℝ :=
  integerMean X (fun n => if orbitMinimum n = k then 1 else 0)

def primeMinimumMass (X k : ℕ) : ℝ :=
  primeMean X (fun p => if orbitMinimum p = k then 1 else 0)

/-- Same-time merging with equal odd-step counts, as required for balanced coalescence. -/
def balancedMerge (t d n : ℕ) : Prop :=
  ∃ j ≤ t, iterate j n = iterate j (n + d) ∧
    oddCount j n = oddCount j (n + d)

def badCoalescenceResidues (t d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ t)).filter (fun r => ¬ balancedMerge t d r)

def heavyResidues (j : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (10 * j))).filter (fun r => 6 * j < oddCount (10 * j) r)

def shiftPairs (X H : ℕ) : Finset (ℕ × ℕ) :=
  (primesUpTo X).product (starts H)

def pairWeight (X H : ℕ) : ℝ :=
  ((shiftPairs X H).card : ℝ)⁻¹

def sourceMean (X H : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ z ∈ shiftPairs X H, pairWeight X H * f z.1

def shiftedMean (X H : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ z ∈ shiftPairs X H, pairWeight X H * f (z.1 + z.2)

def disagreement (X H : ℕ) : ℝ :=
  ∑ z ∈ shiftPairs X H, pairWeight X H *
    (if orbitMinimum z.1 = orbitMinimum (z.1 + z.2) then 0 else 1)

/-- Exact law of p+d, with p uniform among primes <= X and 1 <= d <= H. -/
def windowMass (X H n : ℕ) : ℝ :=
  ∑ z ∈ shiftPairs X H, if z.1 + z.2 = n then pairWeight X H else 0

def uniformMass (X n : ℕ) : ℝ :=
  if n ∈ starts X then (X : ℝ)⁻¹ else 0

def windowDefect (X H : ℕ) : ℝ :=
  ∑ n ∈ starts (X + H), |windowMass X H n - uniformMass X n|

/-- Chosen once, independent of the observable and of the orbit minimum. -/
def windowLength (X : ℕ) : ℕ :=
  ⌈(Real.log (X : ℝ)) ^ 4⌉₊ + 1

def rate (X : ℕ) : ℝ :=
  Real.sqrt (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ))

def BoundedObservable (g : ℕ → ℝ) : Prop :=
  ∀ k, |g k| ≤ 1

/-- Dual L1 (twice conventional total variation) for the actual minimum laws.
No assertion of eventual convergence to one is included. -/
def TotalVariationBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
    ∀ X : ℕ, X₀ ≤ X → ∀ g : ℕ → ℝ, BoundedObservable g →
      |primeMean X (fun n => g (orbitMinimum n)) -
        integerMean X (fun n => g (orbitMinimum n))| ≤ C * rate X

end AttackOnCollatz
