import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# OZT arithmetic and analytic statements

These definitions are the OZT_Parts declarations used by the conditional
theorem. The unverified bridge proofs are independent of this module.
-/

set_option autoImplicit false
noncomputable section

def OZT : Prop :=
  ∀ k : ℕ, Transcendental ℚ (riemannZeta ((2 * k + 3 : ℕ) : ℂ))

namespace OZT

open Polynomial

def z (k : ℕ) : ℂ := riemannZeta ((2 * k + 3 : ℕ) : ℂ)

def normOne (P : Polynomial ℤ) : ℕ :=
  ∑ i ∈ P.support, (P.coeff i).natAbs

def gridTerms (t : ℕ) : ℕ := 32 * (t + 1)^2

def eulerWeight (N j : ℕ) : ℕ :=
  2^N - ∑ r ∈ Finset.range j, Nat.choose N r

def grid (i t : ℕ) : ℚ :=
  let s := 2*i + 3
  let N := gridTerms t
  let A : ℕ := 2^(s-1)
  let u : ℤ := ∑ r ∈ Finset.range N,
    (-1 : ℤ)^r * ((eulerWeight N (r+1) / (r+1)^s : ℕ) : ℤ)
  let a := (u * (A : ℤ)).toNat / (A-1)
  (a : ℚ) / 2^N

end OZT

namespace OZT.AB

open Polynomial

def budget (t : ℕ) : ℕ := 2^(14*t+2)
def modulus (t : ℕ) : ℕ := 2 * budget t
def shell (t : ℕ) : ℕ := 2^(200*t^2)
def period (t : ℕ) : ℕ := 2^(2*t)
def bins (t : ℕ) : ℕ := 4 * budget t * (period t * modulus t)

/-- Equivalent to bin r, with m the integral number of completed periods.
The normalized quantity being rounded is 4 * budget t * p * x^j. -/
def InBin (i t j p r : ℕ) (m : ℤ) : Prop :=
  let v : ℚ := 4 * (budget t : ℚ) * p * grid i (4*t)^j -
    ((bins t : ℚ) * m + r)
  0 ≤ v ∧ v < 1

/-- Order the pair by p > q. Its gap is written 2^v * a with a odd.
The inequality v < 2*t records precisely disagreement modulo period t. -/
def Hit (i t : ℕ) : Prop :=
  ∃ p q v a : ℕ,
    Nat.Prime p ∧ Nat.Prime q ∧
    shell t < q ∧ p ≤ 2 * shell t ∧
    p = q + 2^v * a ∧ v < 2*t ∧ Odd a ∧
    ∀ j ∈ Finset.Icc 1 (2*t), ∃ (r : ℕ) (m n : ℤ),
      r < bins t ∧ InBin i t j p r m ∧ InBin i t j q r n

def PartA : Prop :=
  ∀ i T : ℕ, ∃ t : ℕ, max 12 T ≤ t ∧ Hit i t

def Separated (i t : ℕ) : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree ≤ 2*t →
    normOne P ≤ budget t →
      1 < 2 * (shell t : ℝ) * ‖aeval (z i) P‖

def PartB : Prop :=
  ∀ i T : ℕ, ∃ t : ℕ, max 12 T ≤ t ∧ Separated i t

end OZT.AB
end
