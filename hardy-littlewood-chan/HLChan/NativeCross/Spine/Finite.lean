import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat

/-!
# CX02 — signed cross terms for the Chan mean square

Statement only, following CX_CHAN_MS_B-TIER.txt §77, (325)–(326).
The scalar row is written entirely in terms of finite sums over divisor
vectors, residues, conductors and anchor values. No character estimates
or implication to WX01 are assumed by the definition.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood
namespace NativeCross

/-- Full prefixes at every width, plus both families of square prefixes. -/
def TestRange (k X B Y : ℕ) : Prop :=
  (1 ≤ B ∧ B ≤ X ∧ Y = X) ∨
  (k = 2 ∧ (B = X ∨ 2 * B = X) ∧
    ∃ j : ℕ, 1 ≤ j ∧ Y = j ^ 2 ∧ j ^ 2 ≤ B)

/-- The coordinates are the shifts remaining after the largest shift is erased. -/
abbrev Vec (A : Finset ℕ) (X : ℕ) := ↥A → Fin (2 * X + 1)

variable {A : Finset ℕ} {X : ℕ}

def vectors (A : Finset ℕ) (X : ℕ) : Finset (Vec A X) :=
  Finset.univ.filter fun r : Vec A X =>
    ∀ i : ↥A, 1 ≤ (r i).val ∧ Squarefree (r i).val

def supportAt (r : Vec A X) (p : ℕ) : Finset ↥A :=
  Finset.univ.filter fun i => p ∣ (r i).val

def primesOf (r : Vec A X) : Finset ℕ :=
  (Finset.univ : Finset ↥A).biUnion fun i => (r i).val.primeFactors

/-- On the squarefree vectors this is the least common multiple. -/
def modulus (r : Vec A X) : ℕ := ∏ p ∈ primesOf r, p

/-- The later anchor is m = n + b. The required residues are b − i. -/
def unitClasses (b : ℕ) (r : Vec A X) : Finset ℕ :=
  (Finset.range (modulus r)).filter fun c =>
    Nat.Coprime c (modulus r) ∧
      ∀ i : ↥A, Nat.ModEq (r i).val c (b - i.val)

def shared (r : Vec A X) : Finset ℕ :=
  (primesOf r).filter fun p => 2 ≤ (supportAt r p).card

/-- Equation (308). The witness is tested for existence, never counted. -/
def removable (B : ℕ) (r : Vec A X) (f : ℕ) : Prop :=
  ∃ owner : ↥(f.primeFactors) → ↥A,
    (∀ p, owner p ∈ supportAt r p.val) ∧
    ∀ i : ↥A,
      let parts := f.primeFactors.attach.filter fun p => owner p = i
      let t := ∏ p ∈ parts, p.val
      let g := ∏ p ∈ parts.filter (fun p => p.val ∈ shared r), p.val
      let s := ∏ p ∈ parts.filter (fun p =>
        p.val ∉ shared r ∧ (p.val : ℝ) ≤ Real.log (2 * (X : ℝ)) ^ 2), p.val
      t ^ 2 ≤ B * g * s

/-- Shared primes at i for which another incident coordinate comes first. -/
def laterProduct (r : Vec A X) (rank : ↥A → Fin A.card) (i : ↥A) : ℕ :=
  ∏ p ∈ (shared r).filter (fun p =>
    i ∈ supportAt r p ∧ ∃ j ∈ supportAt r p, rank j < rank i), p

/-- Section 74.3 uses all shared primes of q, including those outside f. -/
def incidenceDrop (B : ℕ) (r : Vec A X) : Prop :=
  let e := ∏ p ∈ shared r, p
  X ≤ e ^ 2 ∨
    ∃ rank : ↥A → Fin A.card, Function.Injective rank ∧
      X ≤ e * ∏ i : ↥A, min B (laterProduct r rank i)

def conductors (B : ℕ) (r : Vec A X) : Finset ℕ :=
  (modulus r).divisors.filter fun f => ¬ removable B r f

/-- Fourier transform in (287), with angular frequency. -/
def W (t : ℝ) : ℝ :=
  (Real.exp 2 + 1 - 2 * Real.exp 1 * Real.cos t) / (1 + t ^ 2)

def vectorWeight (r : Vec A X) : ℝ :=
  ∏ i : ↥A, (-(ArithmeticFunction.moebius (r i).val : ℝ) *
    Real.log ((r i).val : ℝ))

def amplitude (r : Vec A X) (m : ℕ) : ℝ :=
  let a : ℝ := 1 / Real.sqrt (Real.log (X : ℝ))
  vectorWeight r * ArithmeticFunction.vonMangoldt m *
    (m : ℝ) ^ (-(1 / 2 : ℝ) - a) * W (Real.log (m : ℝ)) /
    ((modulus r).totient : ℝ)

/-- The unit test applies to both arguments, including in the diagonal. -/
def kernel (f u v : ℕ) : ℝ :=
  if Nat.Coprime (u * v) f then
    ∏ p ∈ f.primeFactors,
      ((if Nat.ModEq p u v then (p : ℝ) - 1 else 0) - 1)
  else 0

/-- Sum a function of f, m, c and the amplitude over all retained indices.
The nested sums keep different divisor vectors distinct. -/
def sumAtoms (X B Y : ℕ) (D : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ → ℝ) : ℝ :=
  let b := D.sup id
  let A := D.erase b
  ∑ r ∈ (vectors A X).filter (fun r => ¬ incidenceDrop B r),
    ∑ c ∈ unitClasses b r,
      ∑ f ∈ conductors B r,
        ∑ m ∈ Finset.Ioc b (b + Y), F f m c (amplitude r m)

/-- Equation (326). The second sum ranges over ordered indices at the
same conductor, including identical indices and different starts. -/
def signedRow (X B Y : ℕ) (D : Finset ℕ) : ℝ :=
  let total := sumAtoms X B Y D fun f m c a => a * kernel f m c
  let diag := sumAtoms X B Y D fun f m c a =>
    sumAtoms X B Y D fun g n d w =>
      if f = g then a * w * kernel f (m * d) (n * c) else 0
  total ^ 2 - diag

/-- The shifts are positive and distinct. All k-subsets are included. -/
def signedMoment (k X B Y : ℕ) : ℝ :=
  (k.factorial : ℝ) *
    ∑ D ∈ (Finset.Icc 1 B).powersetCard k, signedRow X B Y D

end NativeCross
end MasterPackage.HardyLittlewood
end
