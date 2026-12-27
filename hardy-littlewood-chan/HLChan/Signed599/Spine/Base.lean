import HLChan.NativeCross.Spine.Finite
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact integer scales and lists for §§96, 133 and 138.
Word coordinates use zero-based slots. Shift values themselves start at one. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Signed599

def atN (xs : List ℕ) (j : ℕ) : ℕ := xs[j]?.getD 0

def words : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, s => s.biUnion fun a => (words n s).image (List.cons a)

def lcmList (xs : List ℕ) : ℕ := xs.foldl Nat.lcm 1

def smallProduct (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p

def bitScale (X : ℕ) : ℕ := 1 + Nat.log 2 (2 * X)

def floorRoot (degree n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun a => a ^ degree ≤ n).sup id

def ceilRoot (degree n : ℕ) : ℕ :=
  if n = 0 then 0 else floorRoot degree (n - 1) + 1

def cellWidth (k d B : ℕ) : ℕ := floorRoot (480 * (k - d)) B
def radius (k d B : ℕ) : ℕ := Nat.sqrt (cellWidth k d B)

def order (i : ℕ) : ℕ := i + 8
def prescribed (i : ℕ) : ℕ := Nat.sqrt (order i)

/-- The first argument is the exact padding length. -/
def reverseBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => (n % 2) * 2 ^ m + reverseBits m (n / 2)

def numerator (i : ℕ) : ℕ := 2 * reverseBits i i + 1
def denominator (i : ℕ) : ℕ := 2 ^ (i + 1)
def valuation (i : ℕ) : ℕ :=
  2 ^ (order i - 2) * (2 * (2 ^ i + reverseBits i i) + 1) - 1

def root (i N : ℕ) : ℕ :=
  2 ^ valuation i * (2 * floorRoot i (N ^ (i + 1)) + 1)

def lengthX (i N : ℕ) : ℕ := root i N ^ 2
def widthB (i N : ℕ) : ℕ := ceilRoot (denominator i) (lengthX i N ^ numerator i)

theorem lengthX_pos (i N : ℕ) : 0 < lengthX i N := by
  unfold lengthX root
  positivity

end MasterPackage.HardyLittlewood.Signed599
end
